import DeciENSSE.Core.Words.Marked.Descent

/-! # Short refinements preserving a specified aligned pair of states

Applying the marked descent to a two-coordinate table refines a pair of words (a spine and a
target) within `actionLengthBound`: every visited state, every comparison of cuts, and both
endpoints of the shortened pair occur in the original pair with the same states, and one selected
aligned pair of cuts is preserved with its states.

## Main declarations

- `pair`, `exists_eq_pair`: representing a spine–target pair as a `Fin 2`-indexed tuple.
- `lift_comparison`: lifting a prefix comparison of a refining pair back to the reference pair.
- `exists_marked_refinement_of_actions`: bounded-depth refinement preserving one aligned pair.
-/

namespace DeciENSSE.Core.Words.Marked

open Tuple Tuple.Readers Tuple.Holes.Trie Tuple.Holes.Trie.Reader

variable {α S : Type}

/-- Pack a spine and target into a `Fin 2`-indexed tuple (coordinate `0` is the spine, coordinate
`1` is the target). -/
def pair (u t : List α) (i : Fin 2) : List α := if i = 0 then u else t

/-- Coordinate `0` of `pair u t` is the spine `u`. -/
@[simp] theorem pair_zero (u t : List α) : pair u t 0 = u := rfl

/-- Coordinate `1` of `pair u t` is the target `t`. -/
@[simp] theorem pair_one (u t : List α) : pair u t 1 = t := rfl

/-- Every `Fin 2`-indexed word tuple is of the form `pair u t`. -/
theorem exists_eq_pair (U : Fin 2 → List α) : ∃ u t, U = pair u t :=
  ⟨U 0, U 1, funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩

/-- Any prefix comparison in a refining tuple lifts to a prefix comparison in the reference tuple
with identical cut states (including the case of an empty residual suffix). -/
theorem lift_comparison [DecidableEq α] [DecidableEq S] {T : Table α S 2}
    {U W : Fin 2 → List α} (h : Refines T U W) (i j : Fin 2)
    {s e : ℕ} (hs : s ≤ (U i).length) (he : e ≤ (U j).length)
    (hp : (U j).drop e <+: (U i).drop s) :
    ∃ s₀ ≤ (W i).length, ∃ e₀ ≤ (W j).length, (W j).drop e₀ <+: (W i).drop s₀ ∧
      T.runPrefix U i s = T.runPrefix W i s₀ ∧ T.runPrefix U j e = T.runPrefix W j e₀ := by
  have hc := h.channel_subset i j (Table.pair_mem_channel hs he hp)
  obtain ⟨s₀, hs₀, e₀, he₀, hp₀, eq⟩ := Table.mem_channel.mp hc
  exact ⟨s₀, hs₀, e₀, he₀, hp₀, Prod.mk.inj eq⟩

/-- Transition reader capturing precisely the label visits, comparisons, and endpoints permitted by
a reference tuple `W`. -/
private def refinementReader (T : Table α S 2) (W : Fin 2 → List α) : Reader (Fin 2) α S where
  step := T.step
  start := T.start
  accepts i l := l = enter T.step (T.start i) (.inl i) (W i)
  admits i j l t := ¬ ∃ r s, visits T W i l r ∧ visits T W j t s ∧ s ≠ [] ∧ s <+: r
  admitsFinal i _ l _ := ¬ ∃ r, visits T W i l r

private theorem refinement_iff (T : Table α S 2) (U W : Fin 2 → List α) :
    (refinementReader T W).IsHole U ↔ TransitionRefinement T U W := by
  constructor
  · intro h
    exact ⟨h.eligible, fun i l r hv => not_not.mp (h.terminal i i l r hv),
      fun i j l t r s hv hv' hn hp => not_not.mp (h.proper i j l t r s hv hv' hn hp)⟩
  · intro h
    exact ⟨h.endpoint,
      fun i j l t r s hv hv' hn hp => not_not_intro (h.proper i j l t r s hv hv' hn hp),
      fun i _ l r hv => not_not_intro (h.visit i l r hv)⟩

/-- Shorten a bounded-depth pair within `actionLengthBound` while refining `W` and preserving the
states at one selected aligned pair of cuts. -/
theorem exists_marked_refinement_of_actions [DecidableEq α] [Fintype S] (T : Table α S 2)
    (W : Fin 2 → List α) {d : ℕ}
    (depth : ∀ x, (Tuple.Holes.restLengths W Finset.univ x).card ≤ d)
    {K : ℕ} (acts : ActionBound T.step K) {i j : Fin 2} (a b : ℕ)
    (eqRest : (W i).drop a = (W j).drop b) :
    ∃ U, Refines T U W ∧
      (∃ a' ≤ (U i).length, ∃ b' ≤ (U j).length, (U i).drop a' = (U j).drop b' ∧
        T.runPrefix U i a' = T.runPrefix W i a ∧ T.runPrefix U j b' = T.runPrefix W j b) ∧
      totalLength U ≤ actionLengthBound (Fintype.card S) K d := by
  let D := refinementReader T W
  let label k n := D.last k ((W k).take n)
  have visit k n : D.visits k (W k) (label k n) ((W k).drop n) :=
    ⟨_, (List.take_append_drop ..).symm, rfl⟩
  have original : D.IsHole W := (refinement_iff T W W).mpr
    ⟨fun _ => rfl, fun _ _ r h => ⟨r, h⟩, fun _ _ _ _ r s hr hs hn hp => ⟨r, s, hr, hs, hn, hp⟩⟩
  have mark : Mark D W i j (label i a) (label j b) :=
    ⟨_, visit i a, eqRest ▸ visit j b⟩
  obtain ⟨U, hu, ⟨r, ⟨p, hp, hpl⟩, ⟨q, hq, hql⟩⟩, hlen⟩ :=
    exists_short_marked_of_actions D W original mark depth acts
  have state k n (p : List α) (h : label k n = D.last k p) :
      runFrom T.step (T.start k) p = T.runPrefix W k n := by
    change runFrom D.step (D.start k) p = runFrom D.step (D.start k) ((W k).take n)
    simpa only [label, D.reached_last] using congrArg (reached D.step D.start) h.symm
  refine ⟨U, ((refinement_iff T U W).mp hu).refines, ⟨p.length, by simp [hp], q.length,
    by simp [hq], by simp [hp, hq], ?_, ?_⟩, hlen⟩
  · simpa only [Table.runPrefix, hp, List.take_left] using state i a p hpl
  · simpa only [Table.runPrefix, hq, List.take_left] using state j b q hql

end DeciENSSE.Core.Words.Marked
