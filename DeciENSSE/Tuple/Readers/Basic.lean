import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import DeciENSSE.Tuple.Automata.Basic

/-! # Tables, structural readers, and holes

The decision procedures compile a constraint system and a family of `k` query inequalities into a
finite automaton with `k` start states, one for each query, and search for a *hole*: a tuple
`W : Fin k → List α` of words, one for each coordinate. One automaton is constructed for each
choice of witness modes; when the constraint is satisfiable, all queries fail in a single solution
if and only if at least one of these automata has a hole. This module defines tables, structural
readers, and holes.

A `Table` is a complete deterministic automaton with `k` (not necessarily distinct) start states.
Reading `W i` from start `i` produces a run whose state after the first `a` letters is
`runPrefix W i a`, the state at *cut* `a`. The *channel* from a host coordinate `i` to a target
coordinate `j` is the set of state pairs at cuts `a` of `W i` and `b` of `W j` such that the
suffix of `W j` after `b` is a prefix of the suffix of `W i` after `a`.

A `StructuralReader` extends a table with an absorbing dead state, a set of rejected states closed
under transitions that remain alive, and an admission relation on pairs of host and target states
that never admits a live successor of a rejected state. A tuple is a hole when every run stays
alive and ends in a rejected state (`Eligible`), and no channel contains an admitted pair
(`IsHole`). The small-hole theorem (`Holes.exists_small_hole`) bounds the total length of a
shortest hole.

## Main declarations

- `Table`, `Table.runPrefix`, `Table.endState`, `Table.channel`: multi-start tables, their runs,
  endpoints, and channels.
- `totalLength`, `wordTuplesUpTo`: tuple length and the finite set of bounded-length tuples.
- `StructuralReader`, `StructuralReader.Eligible`, `StructuralReader.IsHole`: structural readers
  and holes.
- `StructuralReader.LiveAlong`, `StructuralReader.rejected_along`,
  `StructuralReader.rejected_of_prefix`: live runs and persistence of rejection along them.
-/

namespace DeciENSSE.Tuple.Readers

open DeciENSSE.Tuple.Automata

/-- A complete deterministic automaton on the state type `S` over the alphabet `α`, with `k` start
states, which need not be distinct. -/
structure Table (α S : Type) (k : ℕ) where
  /-- The transition function. -/
  step : S → α → S
  /-- The start state of each coordinate. -/
  start : Fin k → S

variable {α S : Type} {k : ℕ}

namespace Table

variable (T : Table α S k)

/-- The state of coordinate `i` at cut `a`: the state reached from `T.start i` after reading the
first `a` letters of `W i` (or all of `W i` if `a` exceeds its length). -/
def runPrefix (W : Fin k → List α) (i : Fin k) (a : ℕ) : S :=
  runFrom T.step (T.start i) ((W i).take a)

/-- The endpoint of coordinate `i`: the state reached after reading all of `W i`. -/
def endState (W : Fin k → List α) (i : Fin k) : S := T.runPrefix W i (W i).length

/-- The channel from a host word `x` read from `p` to a target word `y` read from `q`: the pairs of
states at cuts `a` of `x` and `b` of `y` such that `y.drop b` is a prefix of `x.drop a`. Both cuts
range over all positions including the ends, so the empty suffix of the target is compared with
every cut of the host. -/
def pathChannel [DecidableEq α] [DecidableEq S] (p : S) (x : List α) (q : S) (y : List α) :
    Finset (S × S) :=
  (((Finset.range (x.length + 1)) ×ˢ (Finset.range (y.length + 1))).filter
      (fun ab => y.drop ab.2 <+: x.drop ab.1)).image
    (fun ab => (runFrom T.step p (x.take ab.1), runFrom T.step q (y.take ab.2)))

/-- The channel from host coordinate `i` to target coordinate `j`, allowing `i = j`. -/
def channel [DecidableEq α] [DecidableEq S] (W : Fin k → List α) (i j : Fin k) : Finset (S × S) :=
  T.pathChannel (T.start i) (W i) (T.start j) (W j)

/-! ## Basic run and cut lemmas -/

variable {T}

/-- At cut `0`, every coordinate is in its start state. -/
@[simp] theorem runPrefix_zero (W : Fin k → List α) (i : Fin k) :
    T.runPrefix W i 0 = T.start i := by
  simp [runPrefix]

/-- Advancing a cut inside `W i` applies one transition step. -/
theorem runPrefix_succ (W : Fin k → List α) (i : Fin k) {a : ℕ} (h : a < (W i).length) :
    T.runPrefix W i (a + 1) = T.step (T.runPrefix W i a) ((W i)[a]) := by
  simp only [runPrefix]
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, runFrom_snoc]

/-- Cuts at or beyond the length of `W i` all yield the endpoint state. -/
theorem runPrefix_of_le (W : Fin k → List α) (i : Fin k) {a : ℕ} (h : (W i).length ≤ a) :
    T.runPrefix W i a = T.endState W i := by
  simp [endState, runPrefix, List.take_of_length_le h]

/-- Membership characterization for `pathChannel`. -/
theorem mem_pathChannel [DecidableEq α] [DecidableEq S] {p q : S} {x y : List α} {pq : S × S} :
    pq ∈ T.pathChannel p x q y ↔ ∃ a ≤ x.length, ∃ b ≤ y.length,
      y.drop b <+: x.drop a ∧ pq = (runFrom T.step p (x.take a), runFrom T.step q (y.take b)) := by
  simp only [pathChannel, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hp⟩, rfl⟩
    exact ⟨a, ha, b, hb, hp, rfl⟩
  · rintro ⟨a, ha, b, hb, hp, rfl⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, hp⟩, rfl⟩

/-- Membership characterization for `channel`. -/
theorem mem_channel [DecidableEq α] [DecidableEq S] {W : Fin k → List α} {i j : Fin k}
    {pq : S × S} :
    pq ∈ T.channel W i j ↔ ∃ a ≤ (W i).length, ∃ b ≤ (W j).length,
      (W j).drop b <+: (W i).drop a ∧ pq = (T.runPrefix W i a, T.runPrefix W j b) := mem_pathChannel

/-- Any matching pair of cuts contributes its state pair to the channel. -/
theorem pair_mem_channel [DecidableEq α] [DecidableEq S] {W : Fin k → List α} {i j : Fin k}
    {a b : ℕ} (ha : a ≤ (W i).length) (hb : b ≤ (W j).length)
    (h : (W j).drop b <+: (W i).drop a) :
    (T.runPrefix W i a, T.runPrefix W j b) ∈ T.channel W i j :=
  mem_channel.mpr ⟨a, ha, b, hb, h, rfl⟩

/-- The endpoint of a coordinate depends only on its own word. -/
theorem endState_congr {U W : Fin k → List α} {i : Fin k} (h : U i = W i) :
    T.endState U i = T.endState W i := by
  simp only [endState, runPrefix, h]

end Table

/-- The total length of a word tuple, namely the sum of the lengths of its components. -/
def totalLength (W : Fin k → List α) : ℕ := ∑ i, (W i).length

/-- Every component length is bounded by the total length of the tuple. -/
theorem length_le_totalLength (W : Fin k → List α) (i : Fin k) : (W i).length ≤ totalLength W :=
  Finset.single_le_sum (f := fun i => (W i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- The finite set of `k`-tuples of words whose total length is at most `B`. -/
def wordTuplesUpTo [Fintype α] [DecidableEq α] (k B : ℕ) : Finset (Fin k → List α) :=
  (Fintype.piFinset fun _ => wordsUpTo B).filter (fun W => totalLength W ≤ B)

/-- A word tuple lies in `wordTuplesUpTo k B` if and only if its total length is at most `B`. -/
@[simp] theorem mem_wordTuplesUpTo [Fintype α] [DecidableEq α] {B : ℕ} {W : Fin k → List α} :
    W ∈ wordTuplesUpTo k B ↔ totalLength W ≤ B := by
  simp only [wordTuplesUpTo, Finset.mem_filter, Fintype.mem_piFinset, mem_wordsUpTo,
    and_iff_right_iff_imp]
  intro h i
  exact (length_le_totalLength W i).trans h

open Table

/-! ## Structural readers -/

/-- A structural reader: a multi-start table equipped with an absorbing dead state, a set of
rejected states, and an admission relation `admitted host target` on state pairs. Rejection is
preserved by every live transition, and no live successor of a rejected state is admitted as a
target. -/
structure StructuralReader (α S : Type) (k : ℕ) extends Table α S k where
  /-- The absorbing dead state. -/
  dead : S
  /-- The predicate identifying rejected states. -/
  rejected : S → Bool
  /-- The admission relation on pairs `(host, target)`. -/
  admitted : S → S → Bool
  /-- The dead state is absorbing. -/
  step_dead : ∀ a, step dead a = dead
  /-- The dead state is not rejected. -/
  rejected_dead : rejected dead = false
  /-- Rejection is preserved by every transition that remains alive. -/
  rejected_step : ∀ q a, rejected q = true → step q a ≠ dead → rejected (step q a) = true
  /-- No live successor of a rejected state is admitted as a target. -/
  not_admitted_step_of_rejected : ∀ p q a, rejected q = true → step q a ≠ dead →
      admitted p (step q a) = false

namespace StructuralReader

variable (M : StructuralReader α S k)

/-- Coordinate `i` is eligible when its run avoids the dead state at every cut and terminates in a
rejected state. -/
def Eligible (W : Fin k → List α) (i : Fin k) : Prop :=
  (∀ a ≤ (W i).length, M.runPrefix W i a ≠ M.dead) ∧ M.rejected (M.endState W i) = true

/-- A tuple is a hole when every coordinate is eligible and no channel (including `i = j`) contains
an admitted pair. -/
def IsHole [DecidableEq α] [DecidableEq S] (W : Fin k → List α) : Prop :=
  (∀ i, M.Eligible W i) ∧ ∀ i j, ∀ pq ∈ M.channel W i j, M.admitted pq.1 pq.2 = false

instance [DecidableEq S] (W : Fin k → List α) (i : Fin k) : Decidable (M.Eligible W i) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq α] [DecidableEq S] (W : Fin k → List α) : Decidable (M.IsHole W) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Reading `u` from `q` avoids the dead state at every cut. -/
def LiveAlong (q : S) (u : List α) : Prop := ∀ a ≤ u.length, runFrom M.step q (u.take a) ≠ M.dead

instance [DecidableEq S] (q : S) (u : List α) : Decidable (M.LiveAlong q u) :=
  inferInstanceAs (Decidable (∀ a ≤ u.length, _))

variable {M}

/-! ## Live runs -/

/-- The underlying transition system of `M` as a semiautomaton; its start state is unused. -/
private def toSemiautomaton (M : StructuralReader α S k) : Automata.Semiautomaton α S :=
  ⟨M.dead, M.step⟩

private theorem liveAlong_iff_pathSafe (q : S) (u : List α) :
    M.LiveAlong q u ↔ (toSemiautomaton M).PathSafe (· ≠ M.dead) q u := by
  rw [Automata.Semiautomaton.pathSafe_iff]; rfl

/-- A concatenation is live if and only if its prefix is live and its suffix is live from the
intermediate state. -/
theorem liveAlong_append (q : S) (u v : List α) :
    M.LiveAlong q (u ++ v) ↔ M.LiveAlong q u ∧ M.LiveAlong (runFrom M.step q u) v := by
  simp only [liveAlong_iff_pathSafe]
  exact Automata.Semiautomaton.pathSafe_append _ _ q u v

/-- Every prefix of a live word is live. -/
theorem LiveAlong.of_prefix {q : S} {u v : List α} (hl : M.LiveAlong q v) (hp : u <+: v) :
    M.LiveAlong q u := by
  obtain ⟨t, rfl⟩ := hp
  exact ((liveAlong_append q u t).mp hl).1

/-- Along any live run starting from a rejected state, every visited state is rejected. -/
theorem rejected_along {q : S} {u : List α} (hq : M.rejected q = true) (hl : M.LiveAlong q u) :
    ∀ a ≤ u.length, M.rejected (runFrom M.step q (u.take a)) = true := by
  intro a ha
  induction a with
  | zero => simpa using hq
  | succ a ih =>
    have hlt : a < u.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, runFrom_snoc]
    apply M.rejected_step _ _ (ih (by omega))
    have hlive := hl (a + 1) ha
    rwa [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, runFrom_snoc] at hlive

/-- Rejection persists along any live extension of a word. -/
theorem rejected_of_prefix {q : S} {u v : List α} (hp : u <+: v) (hl : M.LiveAlong q v)
    (hr : M.rejected (runFrom M.step q u) = true) :
    M.rejected (runFrom M.step q v) = true := by
  obtain ⟨t, rfl⟩ := hp
  rw [runFrom_append]
  simpa using M.rejected_along hr ((liveAlong_append q u t).mp hl).2 t.length le_rfl

/-! ## Eligible runs -/

/-- Eligibility of a coordinate depends only on its own word. -/
theorem eligible_congr {U W : Fin k → List α} {i : Fin k} (h : U i = W i) :
    M.Eligible U i ↔ M.Eligible W i := by
  simp only [Eligible, Table.endState, Table.runPrefix, h]

/-- Every cut of an eligible coordinate, including cuts beyond its length, avoids the dead state. -/
theorem Eligible.runPrefix_ne {W : Fin k → List α} {i : Fin k} (h : M.Eligible W i) (a : ℕ) :
    M.runPrefix W i a ≠ M.dead := by
  by_cases ha : a ≤ (W i).length
  · exact h.1 a ha
  · rw [runPrefix_of_le W i (by omega)]; exact h.1 _ le_rfl

end StructuralReader

end DeciENSSE.Tuple.Readers
