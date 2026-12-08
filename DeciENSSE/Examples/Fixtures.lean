import DeciENSSE.Core.Words.NonMortal

/-! # Shared example instances for the word layer

Small automata and hole instances supporting the word, self-event, and mixed-variance examples.
They cover branching and mortal states, pending self-events, and the empty alphabet.

## Main declarations

- `CoreExamples.smallInstance`, `CoreExamples.ternaryBranch`, `CoreExamples.ternaryMortal`:
  two-word instances with forced target heads and empty `selfAdmit`.
- `SelfGuardExamples.pending`, `SelfGuardExamples.uniqueBlocked`: instances with nonempty
  `selfAdmit` exhibiting pending or blocked holes.
- `NonMortalExamples.ternaryPending`: a pending self-event over a ternary alphabet.
- `BoundExamples.emptyInstance`: an empty-alphabet instance with nonempty `selfAdmit`.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

namespace CoreExamples

/-- The one-state automaton. -/
def oneDFA : LDFA α (Fin 1) := ⟨0, fun _ _ => 0⟩

/-- The automaton that leaves its start state on every letter and never returns. -/
def emptyHeadDFA : LDFA α (Fin 2) := ⟨0, fun _ _ => 1⟩

/-- `emptyHeadDFA` is in its start state if and only if the word is empty. -/
theorem emptyHead_run_eq_zero (w : Word α) : emptyHeadDFA.run w = 0 ↔ w = [] := by
  have sink (v : Word α) : emptyHeadDFA.runFrom 1 v = 1 := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil => simp [LDFA.run_eq_runFrom, LDFA.runFrom, emptyHeadDFA]
  | cons c w =>
    change emptyHeadDFA.runFrom 1 w = 0 ↔ c :: w = []
    rw [sink]
    simp

/-- A two-word instance built from a given spine automaton, with immediate target rejection, a head
pair only at the empty target, and empty admittance relations. -/
def smallInstance {S : Type} [Fintype S] [DecidableEq S]
    (A : LDFA α S) (bad : Finset S) : TwoWordInstance α S (Fin 1) (Fin 1) (Fin 2) where
  A := A
  B := oneDFA
  A' := oneDFA
  B' := emptyHeadDFA
  bad := bad
  rej := {0}
  admit := ∅
  selfAdmit := ∅
  head := {(0, 0)}

/-- Every `smallInstance` satisfies `ForcedHeads`. -/
theorem smallInstance_forcedHeads {S : Type} [Fintype S] [DecidableEq S]
    (A : LDFA α S) (bad : Finset S) : (smallInstance A bad).ForcedHeads := by
  intro p q hp _ γ hγ i hi
  have hq : q = 0 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hnil := (emptyHead_run_eq_zero γ).mp (hγ.trans hq)
  simp [hnil] at hi

/-- Ternary spine automaton where letter `0` enters an unsafe state and letters `1` and `2` loop
safely. -/
def ternaryBranch : TwoWordInstance (Fin 3) (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance ⟨0, fun q c => if c = 0 then 1 else q⟩ {1}

/-- The start state of `ternaryBranch` is branching. -/
theorem ternary_branching : ternaryBranch.Branching 0 := by
  refine ⟨by decide +kernel, 0, ⟨[], by decide +kernel, rfl⟩,
    ⟨[1], by decide +kernel, by decide +kernel, rfl⟩,
    1, 2, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The empty pair is a hole of `ternaryBranch`. -/
theorem ternary_hole : ternaryBranch.IsHole [] [] := by decide +kernel

/-- The empty pair is a pre-hole of `ternaryBranch`. -/
theorem ternary_preHole : ternaryBranch.IsPreHole [] [] := by decide +kernel

/-- `ternaryBranch` satisfies `ForcedHeads` and `HasHole`. -/
theorem short_hypotheses : ternaryBranch.ForcedHeads ∧ ternaryBranch.HasHole :=
  ⟨smallInstance_forcedHeads _ _, [], [], ternary_hole⟩

/-- `ternaryBranch` satisfies `ForcedHeads` and `NonMortalCase`. -/
theorem nonMortal_hypotheses : ternaryBranch.ForcedHeads ∧ ternaryBranch.NonMortalCase :=
  ⟨smallInstance_forcedHeads _ _, [], [], ternary_preHole, Or.inl ternary_branching⟩

/-- An instance whose safe start state is mortal: every letter enters an unsafe sink. -/
def ternaryMortal : TwoWordInstance (Fin 3) (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance emptyHeadDFA {1}

/-- The empty pair is a mortal hole of `ternaryMortal`. -/
theorem ternary_mortal_hole : ternaryMortal.IsMortalHole [] [] := by decide +kernel

/-- `ternaryMortal` satisfies `ForcedHeads` and `HasMortalHole`. -/
theorem mortal_hypotheses : ternaryMortal.ForcedHeads ∧ ternaryMortal.HasMortalHole :=
  ⟨smallInstance_forcedHeads _ _, [], [], ternary_mortal_hole⟩

/-- Over a unary alphabet, no state is branching. -/
theorem unary_not_branching (I : TwoWordInstance (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 2))
    (q : Fin 2) : ¬ I.Branching q := by
  rintro ⟨_, _, _, _, a, b, hab, _, _⟩
  exact hab (Subsingleton.elim a b)

/-- Over the empty alphabet, every safe state is mortal. -/
theorem empty_mortal :
    (smallInstance (oneDFA (α := Fin 0)) ∅).Mortal 0 := by decide +kernel

end CoreExamples

namespace SelfGuardExamples

/-- Two-state instance admitting only empty heads and carrying a pending self-admittance pair
`(0, 1)`. -/
def pending : TwoWordInstance Bool (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  A := ⟨0, fun _ _ => 0⟩
  B := CoreExamples.emptyHeadDFA
  A' := CoreExamples.emptyHeadDFA
  B' := CoreExamples.emptyHeadDFA
  bad := ∅
  rej := {1}
  admit := ∅
  head := {(0, 0)}
  selfAdmit := {(0, 1)}

/-- `pending` satisfies `ForcedHeads`. -/
theorem pending_forcedHeads : pending.ForcedHeads := by
  intro p q hp _ γ hγ i hi
  have hq : q = 0 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hn := (CoreExamples.emptyHead_run_eq_zero γ).mp (hγ.trans hq)
  simp [hn] at hi

/-- `([false], [false])` is a pre-hole of `pending`. -/
theorem pending_preHole : pending.IsPreHole [false] [false] := by decide +kernel

/-- Extending by `true` yields a hole of `pending`. -/
theorem pending_completed : pending.IsHole [false, true] [false, true] := by decide +kernel

/-- State `0` of `pending` is branching. -/
theorem pending_branching : pending.Branching 0 := by
  refine ⟨by decide, 0, ⟨[], by decide, rfl⟩,
    ⟨[false], by decide, by decide, rfl⟩, false, true, by decide, by decide, by decide⟩

/-- `pending` satisfies `ForcedHeads`, `HasHole`, and `NonMortalCase`. -/
theorem pending_hypotheses : pending.ForcedHeads ∧ pending.HasHole ∧ pending.NonMortalCase :=
  ⟨pending_forcedHeads, ⟨_, _, pending_completed⟩,
    ⟨_, _, pending_preHole, Or.inl pending_branching⟩⟩

/-- Automaton accepting only `[false]` (state `1`), with state `2` as a dead sink. -/
def singletonHead : LDFA Bool (Fin 3) :=
  ⟨0, fun q c => if q = 0 ∧ c = false then 1 else 2⟩

/-- Instance whose unique underlying hole `([], [false])` is blocked by a strict self-event. -/
def uniqueBlocked : TwoWordInstance Bool (Fin 2) (Fin 2) (Fin 2) (Fin 3) where
  A := CoreExamples.emptyHeadDFA
  B := CoreExamples.emptyHeadDFA
  A' := ⟨0, fun _ _ => 0⟩
  B' := singletonHead
  bad := {1}
  rej := {1}
  admit := ∅
  head := {(0, 1)}
  selfAdmit := {(0, 1)}

end SelfGuardExamples

namespace NonMortalExamples

/-- Ternary pending self-event instance: letter `0` is unsafe, whereas `1` and `2` are safe. -/
def ternaryPending : TwoWordInstance (Fin 3) (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  A := CoreExamples.ternaryBranch.A
  B := CoreExamples.emptyHeadDFA
  A' := CoreExamples.emptyHeadDFA
  B' := CoreExamples.emptyHeadDFA
  bad := {1}
  rej := {1}
  admit := ∅
  head := {(0, 0)}
  selfAdmit := {(0, 1)}

/-- `ternaryPending` satisfies `ForcedHeads`. -/
theorem ternaryPending_forcedHeads : ternaryPending.ForcedHeads := by
  intro p q hp _ γ hγ i hi
  have hq : q = 0 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hn := (CoreExamples.emptyHead_run_eq_zero γ).mp (hγ.trans hq)
  simp [hn] at hi

/-- Appending `2` breaks the pending self-event of `ternaryPending`. -/
theorem ternary_pending_completion : ternaryPending.IsHole [1, 2] [1, 2] := by
  apply ternaryPending.preHole_complete (u := [1]) (t := [1])
    (by decide +kernel) (θ := [2])
  · refine ⟨by decide +kernel, ?_⟩
    intro s e he
    exact (Finset.notMem_empty _ he.admitted).elim
  · rintro i j ⟨hij, ⟨_, hj, _⟩, _, _⟩
    have hj : j ≤ 1 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [TwoWordInstance.Keeps, TwoWordInstance.overhang]

end NonMortalExamples

namespace BoundExamples

/-- Empty-alphabet instance with nonempty `selfAdmit`. -/
def emptyInstance : TwoWordInstance (Fin 0) (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  { CoreExamples.smallInstance CoreExamples.oneDFA ∅ with selfAdmit := {(0, 0)} }

end BoundExamples

end DeciENSSE.Core.Words
