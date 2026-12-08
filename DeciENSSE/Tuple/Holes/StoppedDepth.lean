import Mathlib.Data.Fintype.Option
import DeciENSSE.Tuple.Holes.Stopping

/-! # Depth of stopped words

For a test word `x`, `restLengths W F x` is the set of positive lengths `d ≤ |x|` such that the
prefix `x.take d` is a suffix of `W i` for some `i ∈ F`. When `F` is a set of stopped coordinates
of a hole, the maximum cardinality of `restLengths W F x` over all `x` is the *depth* of the
stopped words. Bounding the depth controls both the periods of the rays and the recursion depth of
the trie descent in the proof of the small-hole theorem.

The depth bound follows from a charging argument. Suppose `x.take d` (with `d < |x|`) is a suffix
of a stopped word `W i`. Since `i` stops, the next letter `x[d]` either drives the run of `W i` to
the dead state or is blocked by an earlier stopped target `W j`. If the blocking comparison begins
at or before the start of the suffix match, then `x.take (d + 1)` is a suffix of `W j`, so `d`
transfers its charge to `d + 1` at an earlier position in the stopping order. Otherwise the
obstruction begins inside the matched prefix and is witnessed by a *label* of the state at the
start of the match (`ObstructionBasis`). In that case `d` must be the largest length at which a
match starts with that label, since any longer match would encounter the same obstruction inside
the hole. Every length in `restLengths W F x` therefore equals either `|x|` or the maximum length
of some label minus a shift strictly smaller than `|F|`, yielding a depth bound of `(L + 1) · |F|`
for `L` labels (`card_restLengths_le_of_basis`). Taking the states themselves as labels
(`stateBasis`) yields the bound `(N + 1) · |F|` for an `N`-state reader (`card_restLengths_le`).

## Main declarations

- `restLengths`: positive prefix lengths of a word that occur as suffixes of stopped words.
- `ObstructionBasis`, `stateBasis`: state labelings witnessing dead transitions and admissions.
- `card_restLengths_le_of_basis`, `card_restLengths_le`: upper bounds on the stopped depth.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Readers.Table Finset

variable {α S β : Type} {k : ℕ} {M : StructuralReader α S k} {W : Fin k → List α}

/-- A labeling of states by elements of `β` that witnesses obstructions: whenever reading a word
`w` from a live state `p` reaches the dead state, or reaches a state admitted with a target state
`t`, some label carried by `p` forces the same obstruction from every state carrying it (up to
dying earlier). -/
structure ObstructionBasis (M : StructuralReader α S k) (β : Type) where
  /-- The relation specifying which labels a state carries. -/
  carries : S → β → Prop
  /-- Every dead transition sequence from a live state is witnessed by one of its labels. -/
  dead : ∀ {p w}, p ≠ M.dead → runFrom M.step p w = M.dead →
    ∃ b, carries p b ∧ ∀ q, carries q b → runFrom M.step q w = M.dead
  /-- Every transition sequence from a live state to a state admitted with `t` is witnessed by one
  of its labels, up to the run dying. -/
  admitted : ∀ {p w t}, p ≠ M.dead → M.admitted (runFrom M.step p w) t = true →
    ∃ b, carries p b ∧ ∀ q, carries q b →
      runFrom M.step q w = M.dead ∨ M.admitted (runFrom M.step q w) t = true

/-- The trivial obstruction basis in which each state is its own label. By determinism, a state
witnesses every obstruction encountered from it. -/
def stateBasis (M : StructuralReader α S k) : ObstructionBasis M S where
  carries p b := p = b
  dead := fun {p _} _ h => ⟨p, rfl, fun _ he => he ▸ h⟩
  admitted := fun {p _ _} _ h => ⟨p, rfl, fun _ he => he ▸ Or.inr h⟩

/-- The positive lengths `d ≤ |x|` such that `x.take d` is a suffix of `W i` for some `i ∈ F`. -/
def restLengths [DecidableEq α] (W : Fin k → List α) (F : Finset (Fin k)) (x : List α) :
    Finset ℕ :=
  (range (x.length + 1)).filter fun d => 0 < d ∧ ∃ i ∈ F, x.take d <:+ W i

private theorem live_at_split [DecidableEq α] [DecidableEq S] (hW : M.IsHole W)
    {i : Fin k} {u r : List α} (hw : W i = u ++ r) : runFrom M.step (M.start i) u ≠ M.dead := by
  simpa [runPrefix, hw] using (hW.1 i).1 u.length (by simp [hw])

/-- Label `b` occurs at length `d` when `x.take d` is a suffix of some word `W i` whose state
immediately before that suffix carries `b`. -/
private def Occurs (B : ObstructionBasis M β) (W : Fin k → List α) (x : List α)
    (b : β) (d : ℕ) : Prop :=
  ∃ i u, W i = u ++ x.take d ∧ B.carries (runFrom M.step (M.start i) u) b

open Classical in
/-- The largest length `d ≤ |x|` at which label `b` occurs, or `0` if it never occurs. -/
private noncomputable def lastLength (B : ObstructionBasis M β) (W : Fin k → List α)
    (x : List α) (b : β) : ℕ :=
  ((range (x.length + 1)).filter (Occurs B W x b)).sup id

open Classical in
private theorem lastLength_eq (B : ObstructionBasis M β) {x : List α} {b : β} {d : ℕ}
    (hd : d ≤ x.length) (h : Occurs B W x b d)
    (last : ∀ e, d < e → ¬ Occurs B W x b e) : lastLength B W x b = d := by
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    exact le_of_not_gt fun hgt => last _ hgt (mem_filter.mp he).2
  · exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)

/-- Suppose `x.take d` (with `d < |x|`) is a suffix of `W i`, where `i` stops relative to `F`.
Then either `d` is the last occurrence length of some obstruction label, or `x.take (d + 1)` is a
suffix of `W j` for some `j ∈ F`. -/
private theorem charge_or_transfer [DecidableEq α] [DecidableEq S]
    (B : ObstructionBasis M β) (hW : M.IsHole W) {i : Fin k} {F : Finset (Fin k)}
    (stop : ∀ a, M.step (M.endState W i) a = M.dead ∨ ∃ j ∈ F, Blocked M W i a j)
    {u x : List α} {d : ℕ} (hd : d < x.length) (hu : W i = u ++ x.take d) :
    (∃ b, lastLength B W x b = d) ∨ ∃ j ∈ F, x.take (d + 1) <:+ W j := by
  let a := x[d]
  have hnext : x.take (d + 1) = x.take d ++ [a] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hd]; rfl
  have longer {e : ℕ} (he : d < e) {l : Fin k} {v : List α} (hv : W l = v ++ x.take e) :
      ∃ z, W l = v ++ (x.take d ++ [a]) ++ z := by
    refine ⟨(x.drop (d + 1)).take (e - (d + 1)), ?_⟩
    rw [← hnext, List.append_assoc, ← List.take_add, Nat.add_sub_of_le he, hv]
  have live := live_at_split hW hu
  rcases stop a with dead | ⟨j, hj, p, q, s, hhost, htarget, hadm⟩
  -- Case 1: the next letter kills the run, so any longer match carrying the witness label dies too.
  · have hend : runFrom M.step (runFrom M.step (M.start i) u) (x.take d ++ [a]) = M.dead := by
      simp only [endState, runPrefix, List.take_length, hu, runFrom_append] at dead
      simpa only [runFrom_snoc] using dead
    obtain ⟨b, hb, kills⟩ := B.dead live hend
    refine Or.inl ⟨b, lastLength_eq B hd.le ⟨i, u, hu, hb⟩ ?_⟩
    rintro e he ⟨l, v, hv, hvb⟩
    obtain ⟨z, hz⟩ := longer he hv
    exact live_at_split hW hz (by rw [runFrom_append]; exact kills _ hvb)
  -- Case 2: the next letter is blocked by a target `W j` with `j ∈ F`.
  · have eqn : u ++ (x.take d ++ [a]) = p ++ s := by simpa [hu, List.append_assoc] using hhost
    rcases List.append_eq_append_iff.mp eqn with ⟨r, rfl, hsplit⟩ | ⟨r, rfl, hs⟩
    -- Subcase 2a: the blocking comparison begins inside the match, yielding an obstruction label.
    · rw [runFrom_append] at hadm
      obtain ⟨b, hb, blocks⟩ := B.admitted live hadm
      refine Or.inl ⟨b, lastLength_eq B hd.le ⟨i, u, hu, hb⟩ ?_⟩
      rintro e he ⟨l, v, hv, hvb⟩
      obtain ⟨z, hz⟩ := longer he hv
      have hword : W l = (v ++ r) ++ (s ++ z) := by simpa [hsplit, List.append_assoc] using hz
      rcases blocks _ hvb with kill | bad
      · exact live_at_split hW hword (by rwa [runFrom_append])
      · have safe := (isHole_iff_safeAgainst.mp hW).2 l j _ _ _ _ hword htarget
          (List.prefix_append ..)
        simp [runFrom_append, bad] at safe
    -- Subcase 2b: the blocking comparison begins at or before the match; transfer to `W j`.
    · exact Or.inr ⟨j, hj, q ++ r, by simp [htarget, hs, List.append_assoc, hnext]⟩

/-- For a stopped set `F` of a hole and an obstruction basis with labels in `β`, the depth is at
most `(|β| + 1) · |F|`: every length in `restLengths W F x` equals either `|x|` or the last
occurrence length of a label, minus fewer than `|F|`. -/
theorem card_restLengths_le_of_basis [DecidableEq α] [DecidableEq S] [Fintype β]
    (B : ObstructionBasis M β) (hW : M.IsHole W) {F : Finset (Fin k)} (hF : Stopped M W F)
    (x : List α) : (restLengths W F x).card ≤ (Fintype.card β + 1) * F.card := by
  -- `lengthAt none` records `|x|`, and `lengthAt (some b)` records the last length of label `b`.
  let lengthAt : Option β → ℕ := fun c => c.elim x.length (lastLength B W x)
  have account {F : Finset (Fin k)} (stopped : Stopped M W F) {i : Fin k} (hi : i ∈ F)
      {d : ℕ} (hd : d ≤ x.length) (hm : x.take d <:+ W i) :
      ∃ c t, t < F.card ∧ lengthAt c = d + t := by
    induction stopped generalizing i d with
    | empty => simp at hi
    | @insert G j _ hj stops ih =>
      rw [card_insert_of_notMem hj]
      rcases mem_insert.mp hi with rfl | hold
      · by_cases hend : d = x.length
        · exact ⟨none, 0, by omega, by simpa [lengthAt] using hend.symm⟩
        obtain ⟨u, hu⟩ := hm
        rcases charge_or_transfer B hW stops (by omega : d < x.length) hu.symm with
          ⟨b, hb⟩ | ⟨l, hl, hs⟩
        · exact ⟨some b, 0, by omega, by simpa [lengthAt] using hb⟩
        · obtain ⟨c, t, ht, hc⟩ := ih hl (by omega) hs
          exact ⟨c, t + 1, by omega, by omega⟩
      · obtain ⟨c, t, ht, hc⟩ := ih hold hd hm
        exact ⟨c, t, by omega, hc⟩
  let pairs := (univ : Finset (Option β)) ×ˢ range F.card
  have sub : restLengths W F x ⊆ pairs.image (fun ct => lengthAt ct.1 - ct.2) := by
    intro d hd
    obtain ⟨hle, _, i, hi, hm⟩ := mem_filter.mp hd
    obtain ⟨c, t, ht, hc⟩ := account hF hi (Nat.lt_succ_iff.mp (mem_range.mp hle)) hm
    exact mem_image.mpr ⟨(c, t), mem_product.mpr ⟨mem_univ _, mem_range.mpr ht⟩, by simp [hc]⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [pairs]))

/-- For a stopped set `F` of a hole in an `N`-state reader, the depth is at most `(N + 1) · |F|`. -/
theorem card_restLengths_le [DecidableEq α] [DecidableEq S] [Fintype S]
    (hW : M.IsHole W) {F : Finset (Fin k)} (hF : Stopped M W F) (x : List α) :
    (restLengths W F x).card ≤ (Fintype.card S + 1) * F.card :=
  card_restLengths_le_of_basis (stateBasis M) hW hF x

end DeciENSSE.Tuple.Holes
