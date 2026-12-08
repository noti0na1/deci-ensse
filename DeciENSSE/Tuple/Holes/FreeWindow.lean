import Mathlib.Order.Monotone.Basic
import DeciENSSE.Tuple.Holes.StoppedDepth

/-! # Windows free of suffixes of stopped words

Fix a host word `h` and a set `F` of coordinates, typically the stopped coordinates of a hole. A
factor of `h` *occurs* as a suffix at position `a` when it begins at `a` and is a suffix of `W i`
for some `i ∈ F` (`SuffixAt`). Given a gap function `gap`, the scales `windowScale gap j` grow so
that scale `j + 1` accommodates `gap u + 1` starting positions of a factor of length `u`, where `u`
is scale `j`. Whenever the stopped depth is at most `C`, there is a scale `u = windowScale gap j`
with `j ≤ C` at which the host contains a *free window*: `gap u + 1` consecutive positions at none
of which a factor of length `u` occurs as a suffix of a stopped word (`exists_free_window`).

Otherwise, the factor of `h` of length `windowScale gap (C + 1)` starting at `p` contains an
occurrence of length `windowScale gap C`, which in turn contains one of length
`windowScale gap (C - 1)`, and so on. These nested occurrences have strictly decreasing right
endpoints, so trimming them to the starting position of the innermost occurrence yields `C + 1`
distinct lengths in `restLengths`, contradicting the depth bound.

## Main declarations

- `SuffixAt`: predicate stating that a factor of the host is a suffix of a stopped word.
- `windowScale`, `windowScale_pos`, `windowScale_mono`: search scales and their basic properties.
- `exists_free_window`: existence of a free window at one of the scales `0, …, C`.
-/

namespace DeciENSSE.Tuple.Holes

open Finset

variable {α : Type} {k : ℕ}

/-- The factor of `h` of length `d` beginning at position `a` lies inside `h` and is a suffix of
`W i` for some `i ∈ F`. -/
def SuffixAt (W : Fin k → List α) (F : Finset (Fin k)) (h : List α) (a d : ℕ) : Prop :=
  a + d ≤ h.length ∧ ∃ i ∈ F, (h.drop a).take d <:+ W i

private theorem SuffixAt.trim {W : Fin k → List α} {F : Finset (Fin k)} {h : List α}
    {t d a : ℕ} (occ : SuffixAt W F h t d) (hl : t ≤ a) (hr : a ≤ t + d) :
    SuffixAt W F h a (t + d - a) := by
  obtain ⟨hend, i, hi, hs⟩ := occ
  refine ⟨by omega, i, hi, List.IsSuffix.trans ?_ hs⟩
  have drop := List.drop_suffix (a - t) ((h.drop t).take d)
  rwa [List.drop_take, List.drop_drop, show t + (a - t) = a by omega,
    show d - (a - t) = t + d - a by omega] at drop

/-- The scales of the free-window search: `windowScale gap 0 = 1`, and scale `j + 1` provides room
for `gap u + 1` starting positions of a length-`u` factor, where `u = windowScale gap j`, namely
`windowScale gap (j + 1) = gap u + u + 1`. -/
def windowScale (gap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => gap (windowScale gap j) + windowScale gap j + 1

/-- Every window scale is positive. -/
theorem windowScale_pos (gap : ℕ → ℕ) (j : ℕ) : 0 < windowScale gap j := by
  cases j <;> simp [windowScale]

/-- `windowScale gap` is monotone in the scale index. -/
theorem windowScale_mono (gap : ℕ → ℕ) : Monotone (windowScale gap) :=
  monotone_nat_of_le_succ fun j => by rw [windowScale]; omega

/-- If the stopped depth is at most `C` and `h` has at least `windowScale gap (C + 1)` letters
after position `p`, then at some scale `u = windowScale gap j` with `j ≤ C` there is a free window
of positions `s, …, s + gap u` (with `p ≤ s` and `s + gap u ≤ |h|`) at none of which a length-`u`
factor occurs as a suffix of a stopped word. -/
theorem exists_free_window [DecidableEq α] (W : Fin k → List α) (F : Finset (Fin k))
    {C : ℕ} (depth : ∀ x, (restLengths W F x).card ≤ C)
    (gap : ℕ → ℕ) (h : List α) (p : ℕ) (room : p + windowScale gap (C + 1) ≤ h.length) :
    ∃ j ≤ C, ∃ s ≥ p, s + gap (windowScale gap j) ≤ h.length ∧
      ∀ t, s ≤ t → t ≤ s + gap (windowScale gap j) → ¬ SuffixAt W F h t (windowScale gap j) := by
  by_contra! dense
  -- Inside any window of scale `n`, there are `n` nested occurrences sharing a common start `a`.
  have nested (n : ℕ) (hn : n ≤ C + 1) (s : ℕ) (hs : p ≤ s)
      (fits : s + windowScale gap n ≤ h.length) :
      ∃ a ≥ s, a < s + windowScale gap n ∧ ∃ L : Finset ℕ, L.card = n ∧
        ∀ d ∈ L, 0 < d ∧ a + d < s + windowScale gap n ∧ SuffixAt W F h a d := by
    induction n generalizing s with
    | zero => exact ⟨s, le_rfl, by simp [windowScale], ∅, rfl, by simp⟩
    | succ n ih =>
      simp only [windowScale] at fits ⊢
      obtain ⟨t, hst, ht, occ⟩ := dense n (by omega) s hs (by omega)
      obtain ⟨a, hta, ha, L, hL, lengths⟩ := ih (by omega) t (by omega) occ.1
      have fresh : t + windowScale gap n - a ∉ L := fun hd => by
        have hb := (lengths _ hd).2.1
        omega
      refine ⟨a, by omega, by omega, insert (t + windowScale gap n - a) L,
        by simp [fresh, hL], fun d hd => ?_⟩
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨by omega, by omega, occ.trim hta ha.le⟩
      · obtain ⟨hd', hb, hold⟩ := lengths _ hd
        exact ⟨hd', by omega, hold⟩
  obtain ⟨a, _, _, L, hL, matched⟩ := nested (C + 1) le_rfl p le_rfl room
  have sub : L ⊆ restLengths W F (h.drop a) := by
    intro d hd
    obtain ⟨hpos, _, hlen, i, hi, hm⟩ := matched d hd
    exact mem_filter.mpr ⟨mem_range.mpr (by simp; omega), hpos, i, hi, hm⟩
  have := (card_le_card sub).trans (depth (h.drop a))
  omega

end DeciENSSE.Tuple.Holes
