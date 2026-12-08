import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import DeciENSSE.Core.Words.LDFA

/-! # Two-word hole instances with self-events

An instance of the two-word hole problem with self-events consists of a spine automaton `A` with
unsafe states `bad`, a target automaton `B` with rejected states `rej`, head automata `A'` and
`B'`, an admittance relation `admit` on spine–target state pairs, a self-admittance relation
`selfAdmit` on target state pairs, and a head relation `head` on head state pairs.

A *hole* is a pair of words `(u, t)` such that `u` visits only safe spine states, `t` reaches a
rejected state, no cross comparison up to the first rejected cut is admitted, some aligned
comparison satisfies `head`, and no strict self-comparison of `t` up to the first rejected cut is
self-admitted. In the terminology of `DeciENSSE.Tuple.Readers`, the spine is the host word, unsafe
states are dead, and admitted pairs correspond to admitted comparisons, whereas `head` adds a
positive requirement.

This module also classifies safe spine states into *mortal*, *branching*, and *thin* states, and
decides mortality by enumerating closed sets of safe states (`viable_iff`).

## Main declarations

- `TwoWordInstance`: two-word hole instances with self-admittance.
- `TwoWordInstance.firstRej`, `TwoWordInstance.Event`, `TwoWordInstance.HeadEvent`,
  `TwoWordInstance.SelfEvent`, `TwoWordInstance.IsHole`: first rejected cut, events, head events,
  self-events, and holes.
- `TwoWordInstance.ForcedHeads`, `TwoWordInstance.IsPreHole`: forced target heads and pre-holes.
- `TwoWordInstance.Viable`, `TwoWordInstance.viable_iff`, `TwoWordInstance.Mortal`,
  `TwoWordInstance.Branching`, `TwoWordInstance.Thin`: safe-state classification.
- `TwoWordInstance.IsMortalHole`, `TwoWordInstance.NonMortalCase`: mortal and non-mortal cases.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

/-- An instance of the two-word hole problem with self-events over the alphabet `α`. -/
structure TwoWordInstance (α SA SB SA' SB' : Type*) [Fintype SA] [Fintype SB]
    [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
    [DecidableEq SA'] [DecidableEq SB'] where
  /-- The spine automaton. -/
  A : LDFA α SA
  /-- The target automaton. -/
  B : LDFA α SB
  /-- The head automaton of the spine. -/
  A' : LDFA α SA'
  /-- The head automaton of the target. -/
  B' : LDFA α SB'
  /-- The unsafe spine states. -/
  bad : Finset SA
  /-- The rejected target states. -/
  rej : Finset SB
  /-- Admitted pairs of spine and target states at cross comparisons. -/
  admit : Finset (SA × SB)
  /-- Self-admitted pairs of target states at strict self-comparisons of the target. -/
  selfAdmit : Finset (SB × SB)
  /-- Required head-state pairs at an aligned comparison. -/
  head : Finset (SA' × SB')

namespace TwoWordInstance

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-! ## Safety and first rejected cut -/

/-- Reading `w` from `q` in the spine automaton visits only safe states, including both endpoints.
-/
def SafeFrom (q : SA) (w : Word α) : Prop := I.A.PathSafe (· ∉ I.bad) q w

/-- Path safety is decidable by checking every cut. -/
instance instDecidableSafeFrom (q : SA) (w : Word α) : Decidable (I.SafeFrom q w) :=
  decidable_of_iff _ (I.A.pathSafe_iff _ q w).symm

/-- Safety is the absence of unsafe states at every cut along the run. -/
theorem safeFrom_iff {q : SA} {w : Word α} :
    I.SafeFrom q w ↔ ∀ s ≤ w.length, I.A.runFrom q (w.take s) ∉ I.bad :=
  I.A.pathSafe_iff _ q w

/-- The empty path is safe if and only if its starting state is safe. -/
theorem safeFrom_nil {q : SA} : I.SafeFrom q [] ↔ q ∉ I.bad := Iff.rfl

/-- Safety of a concatenation splits into safety of its two factors. -/
theorem safeFrom_append {q : SA} {u v : Word α} :
    I.SafeFrom q (u ++ v) ↔ I.SafeFrom q u ∧ I.SafeFrom (I.A.runFrom q u) v :=
  I.A.pathSafe_append _ q u v

/-- Safety of a nonempty word splits into safety of the start state and the remaining run. -/
theorem safeFrom_cons {q : SA} {c : α} {w : Word α} :
    I.SafeFrom q (c :: w) ↔ q ∉ I.bad ∧ I.SafeFrom (I.A.step q c) w := Iff.rfl

/-- The first rejected cut of the target, found by ascending search over cuts `0, ..., t.length`. -/
def firstRej (t : Word α) : Option ℕ :=
  (List.range (t.length + 1)).find? (fun e => decide (I.B.atCut t e ∈ I.rej))

/-- `firstRej t = some j` if and only if `j` is the least rejected cut of `t`. -/
theorem firstRej_eq_some_iff (t : Word α) (j : ℕ) :
    I.firstRej t = some j ↔ I.B.atCut t j ∈ I.rej ∧ j ≤ t.length ∧
      ∀ i < j, I.B.atCut t i ∉ I.rej := by
  simp [firstRej, List.find?_range_eq_some, Nat.lt_add_one_iff]

/-- `firstRej t = none` if and only if no cut of `t` is rejected. -/
theorem firstRej_eq_none_iff (t : Word α) :
    I.firstRej t = none ↔ ∀ i ≤ t.length, I.B.atCut t i ∉ I.rej := by
  simp [firstRej, List.find?_eq_none, Nat.lt_add_one_iff]

/-! ## Comparisons, events, holes, and pre-holes -/

/-- A cross comparison: the target suffix at `e` is a prefix of the spine suffix at `s`. -/
structure Cross (u t : Word α) (s e : ℕ) : Prop where
  left_le : s ≤ u.length
  right_le : e ≤ t.length
  isPrefix : (t.drop e).IsPrefix (u.drop s)

/-- Cross comparisons are decidable at fixed cuts. -/
instance instDecidableCross [DecidableEq α] (u t : Word α) (s e : ℕ) :
    Decidable (Cross u t s e) :=
  decidable_of_iff (s ≤ u.length ∧ e ≤ t.length ∧ (t.drop e).IsPrefix (u.drop s))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- An aligned comparison: the spine suffix at `s` equals the target suffix at `e`. -/
structure Aligned (u t : Word α) (s e : ℕ) : Prop where
  left_le : s ≤ u.length
  right_le : e ≤ t.length
  drop_eq : u.drop s = t.drop e

/-- Aligned comparisons are decidable at fixed cuts. -/
instance instDecidableAligned [DecidableEq α] (u t : Word α) (s e : ℕ) :
    Decidable (Aligned u t s e) :=
  decidable_of_iff (s ≤ u.length ∧ e ≤ t.length ∧ u.drop s = t.drop e)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- An event: an admitted cross comparison whose target cut lies at or before `firstRej t`. -/
structure Event (u t : Word α) (s e : ℕ) : Prop where
  cross : Cross u t s e
  le_firstRej : ∃ j ∈ I.firstRej t, e ≤ j
  admitted : (I.A.atCut u s, I.B.atCut t e) ∈ I.admit

/-- Events are decidable at fixed cuts. -/
instance instDecidableEvent [DecidableEq α] (u t : Word α) (s e : ℕ) :
    Decidable (I.Event u t s e) :=
  decidable_of_iff
    (Cross u t s e ∧ (∃ j ∈ I.firstRej t, e ≤ j) ∧ (I.A.atCut u s, I.B.atCut t e) ∈ I.admit)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- A head event: an aligned comparison whose head-automaton states belong to `head`. -/
structure HeadEvent (u t : Word α) (s e : ℕ) : Prop where
  aligned : Aligned u t s e
  head : (I.A'.atCut u s, I.B'.atCut t e) ∈ I.head

/-- Head events are decidable at fixed cuts. -/
instance instDecidableHeadEvent [DecidableEq α] (u t : Word α) (s e : ℕ) :
    Decidable (I.HeadEvent u t s e) :=
  decidable_of_iff (Aligned u t s e ∧ (I.A'.atCut u s, I.B'.atCut t e) ∈ I.head)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- The word pair `(u, t)` admits a head event. -/
def HasHeadEvent (u t : Word α) : Prop :=
  ∃ s ≤ u.length, ∃ e ≤ t.length, I.HeadEvent u t s e

/-- Existence of a head event is decidable. -/
instance instDecidableHasHeadEvent [DecidableEq α] (u t : Word α) :
    Decidable (I.HasHeadEvent u t) :=
  inferInstanceAs (Decidable (∃ s ≤ u.length, ∃ e ≤ t.length, I.HeadEvent u t s e))

/-- A self-event: a self-admitted strict self-comparison of `t` at or before `firstRej t`. -/
structure SelfEvent (t : Word α) (i j : ℕ) : Prop where
  lt : i < j
  cross : Cross t t i j
  le_firstRej : ∃ k ∈ I.firstRej t, j ≤ k
  admitted : (I.B.atCut t i, I.B.atCut t j) ∈ I.selfAdmit

/-- Self-events are decidable at fixed cuts. -/
instance instDecidableSelfEvent [DecidableEq α] (t : Word α) (i j : ℕ) :
    Decidable (I.SelfEvent t i j) :=
  decidable_of_iff
    (i < j ∧ Cross t t i j ∧ (∃ k ∈ I.firstRej t, j ≤ k) ∧
      (I.B.atCut t i, I.B.atCut t j) ∈ I.selfAdmit)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The target `t` has no self-event. -/
def NoSelfEvent (t : Word α) : Prop :=
  ∀ i ≤ t.length, ∀ j ≤ t.length, ¬ I.SelfEvent t i j

/-- Absence of self-events is decidable. -/
instance instDecidableNoSelfEvent [DecidableEq α] (t : Word α) : Decidable (I.NoSelfEvent t) :=
  inferInstanceAs (Decidable (∀ i ≤ t.length, ∀ j ≤ t.length, ¬ I.SelfEvent t i j))

/-- Absence of self-events may be quantified over all natural indices. -/
theorem noSelfEvent_iff (t : Word α) : I.NoSelfEvent t ↔ ∀ i j, ¬ I.SelfEvent t i j := by
  constructor
  · intro h i j he
    exact h i he.cross.left_le j he.cross.right_le he
  · intro h i _ j _
    exact h i j

/-- A hole: a safe spine, a target with a rejected cut, no event, a head event, and no
self-event. -/
structure IsHole (u t : Word α) : Prop where
  safe : I.SafeFrom I.A.start u
  hasRej : (I.firstRej t).isSome = true
  noEvent : ∀ s ≤ u.length, ∀ e ≤ t.length, ¬ I.Event u t s e
  hasHead : I.HasHeadEvent u t
  noSelf : I.NoSelfEvent t

/-- Holes are decidable. -/
instance instDecidableIsHole [DecidableEq α] (u t : Word α) : Decidable (I.IsHole u t) :=
  decidable_of_iff
    (I.SafeFrom I.A.start u ∧ (I.firstRej t).isSome = true ∧
      (∀ s ≤ u.length, ∀ e ≤ t.length, ¬ I.Event u t s e) ∧ I.HasHeadEvent u t ∧ I.NoSelfEvent t)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- The instance admits a hole. -/
def HasHole : Prop := ∃ u t, I.IsHole u t

/-- Forced target heads: for every head pair `(p, q)` with `p` reachable in `A'`, no word reaching
`q` in `B'` has a rejected proper prefix. -/
def ForcedHeads : Prop :=
  ∀ p q, (p, q) ∈ I.head → I.A'.Reachable p →
    ∀ γ, I.B'.run γ = q → ∀ i < γ.length, I.B.atCut γ i ∉ I.rej

/-- A pre-hole: a safe spine, a target whose first rejected cut is its endpoint, a head event, and
no event at an aligned comparison. Self-events are strictly unaligned, so `selfAdmit` plays no role
here. -/
structure IsPreHole (u t : Word α) : Prop where
  safe : I.SafeFrom I.A.start u
  firstRej_end : I.firstRej t = some t.length
  hasHead : I.HasHeadEvent u t
  noAlignedEvent : ∀ s ≤ u.length, ∀ e ≤ t.length, ¬ (I.Event u t s e ∧ Aligned u t s e)

/-- Pre-holes are decidable. -/
instance instDecidableIsPreHole [DecidableEq α] (u t : Word α) : Decidable (I.IsPreHole u t) :=
  decidable_of_iff
    (I.SafeFrom I.A.start u ∧ I.firstRej t = some t.length ∧ I.HasHeadEvent u t ∧
      ∀ s ≤ u.length, ∀ e ≤ t.length, ¬ (I.Event u t s e ∧ Aligned u t s e))
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-! ## Safe-state classification and surviving comparisons -/

/-- Reachability in the safe subgraph of the spine automaton (including empty paths). -/
def SafeReachable (q r : SA) : Prop :=
  ∃ w, I.SafeFrom q w ∧ I.A.runFrom q w = r

/-- `q` lies on a nonempty safe cycle of the spine automaton. -/
def Cyclic (q : SA) : Prop :=
  ∃ w, w ≠ [] ∧ I.SafeFrom q w ∧ I.A.runFrom q w = q

/-- An infinite word is safe from `q` when every state along its spine run is safe. -/
def InfiniteSafe (q : SA) (ξ : ℕ → α) : Prop :=
  ∀ n, I.A.streamRun q ξ n ∉ I.bad

/-- A finite certificate for an infinite safe continuation: a set of safe states containing `q` in
which every state has a safe outgoing transition back into the set. -/
def Viable (q : SA) : Prop :=
  ∃ T : Finset SA, q ∈ T ∧ ∀ r ∈ T, r ∉ I.bad ∧ ∃ c : α, I.A.step r c ∈ T

/-- Viability is decidable over a finite alphabet. -/
instance instDecidableViable [Fintype α] (q : SA) : Decidable (I.Viable q) :=
  inferInstanceAs
    (Decidable (∃ T : Finset SA, q ∈ T ∧ ∀ r ∈ T, r ∉ I.bad ∧ ∃ c : α, I.A.step r c ∈ T))

/-- A state is viable if and only if some infinite word is safe from it. -/
theorem viable_iff (q : SA) : I.Viable q ↔ ∃ ξ, I.InfiniteSafe q ξ := by
  classical
  constructor
  · rintro ⟨T, hq, hT⟩
    let next (r : {r // r ∈ T}) : α := (hT r r.property).2.choose
    have hn (r : {r // r ∈ T}) : I.A.step r (next r) ∈ T :=
      (hT r r.property).2.choose_spec
    let path : ℕ → {r // r ∈ T} := fun n =>
      Nat.rec ⟨q, hq⟩ (fun _ r => ⟨I.A.step r (next r), hn r⟩) n
    let ξ : ℕ → α := fun n => next (path n)
    have hp (n) : I.A.streamRun q ξ n = (path n).val := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun r => I.A.step r (ξ n)) ih
    refine ⟨ξ, fun n => ?_⟩
    rw [hp]
    exact (hT _ (path n).property).1
  · rintro ⟨ξ, hξ⟩
    let T := (Set.range (I.A.streamRun q ξ)).toFinite.toFinset
    have memT (r) : r ∈ T ↔ ∃ n, I.A.streamRun q ξ n = r := by simp [T]
    refine ⟨T, (memT q).2 ⟨0, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨n, rfl⟩ := (memT r).1 hr
    exact ⟨hξ n, ξ n, (memT _).2 ⟨n + 1, rfl⟩⟩

/-- Mortal states are safe states admitting no infinite safe continuation. -/
def Mortal (q : SA) : Prop := q ∉ I.bad ∧ ¬ I.Viable q

/-- Mortality is decidable over a finite alphabet. -/
instance instDecidableMortal [Fintype α] (q : SA) : Decidable (I.Mortal q) :=
  inferInstanceAs (Decidable (q ∉ I.bad ∧ ¬ I.Viable q))

/-- A safe state that safely reaches a cyclic state with two distinct safe outgoing letters. -/
def Branching (q : SA) : Prop :=
  q ∉ I.bad ∧ ∃ r, I.SafeReachable q r ∧ I.Cyclic r ∧
    ∃ a b : α, a ≠ b ∧ I.A.step r a ∉ I.bad ∧ I.A.step r b ∉ I.bad

/-- A safe state that is neither mortal nor branching. -/
def Thin (q : SA) : Prop := q ∉ I.bad ∧ ¬ I.Mortal q ∧ ¬ I.Branching q

/-- A mortal hole: a hole whose spine ends in a mortal state. -/
def IsMortalHole (u t : Word α) : Prop := I.IsHole u t ∧ I.Mortal (I.A.run u)

/-- Mortal holes are decidable over a finite alphabet. -/
instance instDecidableIsMortalHole [Fintype α] [DecidableEq α] (u t : Word α) :
    Decidable (I.IsMortalHole u t) :=
  inferInstanceAs (Decidable (I.IsHole u t ∧ I.Mortal (I.A.run u)))

/-- The instance admits a mortal hole. -/
def HasMortalHole : Prop := ∃ u t, I.IsMortalHole u t

/-- The cross comparison `(s, e)` survives every finite common extension along `ξ`. -/
def Survives (u t : Word α) (s e : ℕ) (ξ : ℕ → α) : Prop :=
  ∀ n, ((t ++ streamPrefix ξ n).drop e).IsPrefix ((u ++ streamPrefix ξ n).drop s)

/-- No event of `(u, t)` survives extension along `ξ`. -/
def SurvivorFree (u t : Word α) (ξ : ℕ → α) : Prop :=
  ∀ s e, I.Event u t s e → ¬ Survives u t s e ξ

/-- No self-event of `t` survives extension along `ξ`. -/
def SelfSurvivorFree (t : Word α) (ξ : ℕ → α) : Prop :=
  ∀ i j, I.SelfEvent t i j → ¬ Survives t t i j ξ

/-- The non-mortal cases: a pre-hole whose spine ends in a branching state, or in a thin state
admitting an infinite safe continuation that no event and no self-event survives. -/
def NonMortalCase : Prop :=
  ∃ u t, I.IsPreHole u t ∧
    (I.Branching (I.A.run u) ∨
      (I.Thin (I.A.run u) ∧ ∃ ξ,
        I.InfiniteSafe (I.A.run u) ξ ∧ I.SurvivorFree u t ξ ∧ I.SelfSurvivorFree t ξ))

end TwoWordInstance

end DeciENSSE.Core.Words
