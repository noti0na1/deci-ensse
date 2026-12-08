import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import DeciENSSE.Tuple.Holes.FreeWindow

/-! # Free loops

Fix a host word `h` read from a state `p` and a set `F` of stopped coordinates. For a window
length `u`, the *right context* of a cut of `h` is the set of suffixes of stopped words of length
at most `u` that occur as prefixes of the suffix of `h` after the cut (`shortSuffixes`,
`SamePrefixes`). A *free loop* consists of two cuts `first < last` sharing both their automaton
state and their right context, such that no length-`u` suffix of a stopped word starts in
`[first, last)` (`FreeLoop`).

Any two cuts inside a free window (`exists_free_window`) satisfy the freedom condition. Moreover,
the elements of a right context are all prefixes of the same word, so they form a prefix chain
uniquely determined by its longest element. Since there are at most `1 + k(u + 1)` short suffixes,
the pigeonhole principle applied to pairs of state and longest right-context element yields a free
loop (`exists_free_loop`). For a reader with `N` states and stopped depth at most `C`, the loop
length is bounded by `periodRadius k N C ≤ (2(k + 2)(N + 2))^(C + 1)` (`periodRadius_le`).

## Main declarations

- `SamePrefixes`, `shortSuffixes`: bounded-length right contexts of cuts.
- `FreeLoop`: a loop matching state and right context while avoiding length-`window` stopped
  suffixes.
- `periodRadius`, `periodRadius_le`: explicit bound on the length of a free loop.
- `exists_free_loop`: every sufficiently long host contains a short free loop.
-/

namespace DeciENSSE.Tuple.Holes

open Finset Readers

variable {α S : Type} {k : ℕ}

/-- Two words `x` and `y` share the same set of prefixes belonging to the finite dictionary `D`. -/
def SamePrefixes (D : Finset (List α)) (x y : List α) : Prop :=
  ∀ s ∈ D, s <+: x ↔ s <+: y

/-- `SamePrefixes D` is symmetric. -/
theorem SamePrefixes.symm {D : Finset (List α)} {x y : List α} (h : SamePrefixes D x y) :
    SamePrefixes D y x := fun s hs => (h s hs).symm

/-- `SamePrefixes D` is transitive. -/
theorem SamePrefixes.trans {D : Finset (List α)} {x y z : List α}
    (h : SamePrefixes D x y) (h' : SamePrefixes D y z) : SamePrefixes D x z :=
  fun s hs => (h s hs).trans (h' s hs)

/-- When `D` is closed under suffixes, prepending a common word `z` preserves `SamePrefixes D`. -/
theorem SamePrefixes.append_left {D : Finset (List α)} (closed : ∀ s ∈ D, ∀ r, r <:+ s → r ∈ D)
    {x y : List α} (h : SamePrefixes D x y) (z : List α) : SamePrefixes D (z ++ x) (z ++ y) := by
  induction z with
  | nil => exact h
  | cons a z ih =>
    intro s hs
    cases s with
    | nil => simp
    | cons b s => simp [ih s (closed _ hs s (List.suffix_cons ..))]

/-- The empty word together with all suffixes of length at most `u` of words `W j` for `j ∈ F`. -/
def shortSuffixes [DecidableEq α] (W : Fin k → List α) (F : Finset (Fin k)) (u : ℕ) :
    Finset (List α) :=
  insert [] (F.biUnion fun j => (range (u + 1)).image (fun d => (W j).drop ((W j).length - d)))

/-- Membership characterization for `shortSuffixes`. -/
theorem mem_shortSuffixes [DecidableEq α] {W : Fin k → List α} {F : Finset (Fin k)}
    {u : ℕ} {s : List α} :
    s ∈ shortSuffixes W F u ↔ s = [] ∨ s.length ≤ u ∧ ∃ j ∈ F, s <:+ W j := by
  simp only [shortSuffixes, mem_insert, mem_biUnion, mem_image, mem_range]
  apply or_congr_right
  constructor
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨by simp; omega, j, hj, List.drop_suffix ..⟩
  · rintro ⟨hd, j, hj, hs⟩
    exact ⟨j, hj, s.length, by omega, (List.suffix_iff_eq_drop.mp hs).symm⟩

/-- `shortSuffixes W F u` is closed under taking suffixes. -/
theorem shortSuffixes_closed [DecidableEq α] {W : Fin k → List α} {F : Finset (Fin k)} {u : ℕ}
    (s : List α) (hs : s ∈ shortSuffixes W F u) (r : List α) (hr : r <:+ s) :
    r ∈ shortSuffixes W F u := by
  rw [mem_shortSuffixes] at hs ⊢
  rcases hs with rfl | ⟨hlen, j, hj, h⟩
  · exact Or.inl (List.suffix_nil.mp hr)
  · exact Or.inr ⟨hr.length_le.trans hlen, j, hj, hr.trans h⟩

/-- The set `shortSuffixes W F u` has cardinality at most `1 + k(u + 1)`. -/
private theorem card_shortSuffixes_le [DecidableEq α] (W : Fin k → List α) (F : Finset (Fin k))
    (u : ℕ) : (shortSuffixes W F u).card ≤ 1 + k * (u + 1) := by
  calc
    _ ≤ (∑ j ∈ F, ((range (u + 1)).image (fun d => (W j).drop ((W j).length - d))).card) + 1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right card_biUnion_le _)
    _ ≤ (∑ _j ∈ F, (u + 1)) + 1 :=
      Nat.add_le_add_right (sum_le_sum fun _ _ => card_image_le.trans (by simp)) _
    _ ≤ _ := by
      have hF := F.card_le_univ
      simp only [Fintype.card_fin] at hF
      simp only [sum_const, nsmul_eq_mul]
      nlinarith

/-- A *free loop* of a host word `h` read from `p`: two cuts `first < last` sharing both their
state and their right context in `shortSuffixes W F window`, such that no length-`window` suffix
of a word in `F` begins at any position in `[first, last)`. -/
structure FreeLoop [DecidableEq α] (T : Table α S k) (p : S) (W : Fin k → List α)
    (F : Finset (Fin k)) (h : List α) where
  /-- The length threshold up to which suffixes of words in `F` are tracked. -/
  window : ℕ
  /-- The starting cut of the loop. -/
  first : ℕ
  /-- The ending cut of the loop. -/
  last : ℕ
  /-- The window length is positive. -/
  window_pos : 0 < window
  /-- The loop has positive length. -/
  nonempty : first < last
  /-- The loop ends within the host word. -/
  within : last ≤ h.length
  /-- The two cuts reach the same state. -/
  state_eq : runFrom T.step p (h.take first) = runFrom T.step p (h.take last)
  /-- The two cuts have the same right context. -/
  right_eq : SamePrefixes (shortSuffixes W F window) (h.drop first) (h.drop last)
  /-- No length-`window` suffix of a word in `F` starts inside `[first, last)`. -/
  free : ∀ t, first ≤ t → t < last → ¬ SuffixAt W F h t window

/-- Among all words in `D` that are prefixes of `w`, a longest one has every other matching prefix
in `D` as a prefix. -/
private theorem exists_longest_match [DecidableEq α] (D : Finset (List α)) (hn : [] ∈ D)
    (w : List α) : ∃ m ∈ D, m <+: w ∧ ∀ s ∈ D, s <+: w → s <+: m := by
  let P := D.filter (· <+: w)
  obtain ⟨m, hm, hmax⟩ := P.exists_max_image List.length
    ⟨[], mem_filter.mpr ⟨hn, List.nil_prefix⟩⟩
  obtain ⟨hD, hw⟩ := mem_filter.mp hm
  exact ⟨m, hD, hw, fun s hs hsw => List.prefix_of_prefix_length_le hsw hw
    (hmax _ (mem_filter.mpr ⟨hs, hsw⟩))⟩

/-- Upper bound on the length of a free loop for `k` coordinates, `N` states, and stopped depth at
most `C`: scale `C + 1` of the free-window search with gap function `u ↦ N · (1 + k(u + 1))`, which
bounds the number of `(state, right context)` pairs for window length `u`. -/
def periodRadius (k N C : ℕ) : ℕ := windowScale (fun u => N * (1 + k * (u + 1))) (C + 1)

/-- The free-loop length bound satisfies `periodRadius k N C ≤ (2(k + 2)(N + 2))^(C + 1)`. -/
theorem periodRadius_le (k N C : ℕ) :
    periodRadius k N C ≤ (2 * (k + 2) * (N + 2)) ^ (C + 1) := by
  let g u := N * (1 + k * (u + 1))
  have bound (j : ℕ) : windowScale g j ≤ (2 * (k + 2) * (N + 2)) ^ j := by
    induction j with
    | zero => simp [windowScale]
    | succ j ih =>
      let u := windowScale g j
      have hu : 1 ≤ u := windowScale_pos g j
      calc
        _ = N * (1 + k * (u + 1)) + u + 1 := rfl
        _ ≤ u * (2 * (k + 2) * (N + 2)) := by
          have hkn := Nat.mul_le_mul_left (N * k) hu
          have hn := Nat.mul_le_mul_left N hu
          nlinarith
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih
  exact bound (C + 1)

/-- If the stopped depth is at most `C` and the host has at least `periodRadius k N C` letters
after cut `start`, then `h` admits a free loop starting at or after `start` of length at most
`periodRadius k N C`. -/
theorem exists_free_loop [DecidableEq α] [Fintype S] (T : Table α S k) (p : S)
    (W : Fin k → List α) (F : Finset (Fin k)) {C : ℕ}
    (depth : ∀ x, (restLengths W F x).card ≤ C) (h : List α) (start : ℕ)
    (room : start + periodRadius k (Fintype.card S) C ≤ h.length) :
    ∃ L : FreeLoop T p W F h, start ≤ L.first ∧
      L.last - L.first ≤ periodRadius k (Fintype.card S) C := by
  let g u := Fintype.card S * (1 + k * (u + 1))
  obtain ⟨j, hj, s, hstart, hlen, free⟩ := exists_free_window W F depth g h start room
  set u := windowScale g j
  let D := shortSuffixes W F u
  have hn : [] ∈ D := Finset.mem_insert_self ..
  choose m hm hp hall using exists_longest_match D hn
  -- Apply the pigeonhole principle to the state and longest right-context element at each cut.
  let f (a : Fin (g u + 1)) : S × {r // r ∈ D} :=
    (runFrom T.step p (h.take (s + a)), ⟨m (h.drop (s + a)), hm _⟩)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    have hcard := Nat.mul_le_mul_left (Fintype.card S) (card_shortSuffixes_le W F u)
    simpa [g, D] using Nat.lt_succ_of_le hcard)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hv : (a : ℕ) < b := hlt
  have hb : (b : ℕ) ≤ g u := Nat.le_of_lt_succ b.isLt
  have hs := congrArg Prod.fst he
  have hmeq : m (h.drop (s + a)) = m (h.drop (s + b)) := congrArg (fun z => z.2.val) he
  have right : SamePrefixes D (h.drop (s + a)) (h.drop (s + b)) := by
    intro r hr
    have test w : r <+: w ↔ r <+: m w := ⟨hall w r hr, fun hrm => hrm.trans (hp w)⟩
    exact (test _).trans (hmeq ▸ (test _).symm)
  let L : FreeLoop T p W F h := ⟨u, s + a, s + b, windowScale_pos _ _, by omega, by omega,
    hs, right, fun t hlo hhi => free t (by omega) (by omega)⟩
  have hrad : g u + u + 1 ≤ periodRadius k (Fintype.card S) C :=
    windowScale_mono g (show j + 1 ≤ C + 1 by omega)
  exact ⟨L, by dsimp [L]; omega, by dsimp [L]; omega⟩

end DeciENSSE.Tuple.Holes
