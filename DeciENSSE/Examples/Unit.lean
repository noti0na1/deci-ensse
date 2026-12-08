import DeciENSSE.Examples.Summaries
import DeciENSSE.Core.Mixed.Unit.UnitBound

/-! # Examples for condition (U)

Concrete instances exercising unit holes, `decideCondU`, and arity-zero behavior for condition (U).

## Main declarations

- `UnitExamples`: unit holes and condition (U) decision examples at ternary and zero arity.
-/

namespace DeciENSSE.Core.Mixed.UnitExamples

open Core.Words Core.Full LeafHornExamples MembershipExamples

/-- The empty antecedent over `Unit` is satisfiable at every arity and variance. -/
theorem empty_sat {n : ℕ} (c : Fin n → Bool) :
    ∃ ρ : Unit → Tree n, SatT c ρ [] :=
  ⟨fun _ => Tree.bot, by simp [SatT]⟩

/-- The empty word admits no self-event. -/
theorem not_selfEvent_nil {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (c : Fin n → Bool) (φ : List (LitT n X)) (p : X × Bool) (i j : ℕ) :
    ¬ SelfEvent c φ p [] i j := by
  rintro ⟨hij, hj, -⟩
  simp at hj
  omega

/-- Unit hole at the empty word on `([], headSystem)`. -/
theorem epsilon_hole :
    UnitHole ternaryVariance ([] : List (LitT 3 Unit)) headSystem ((), false) [] :=
  ⟨(targetDFA_unit ((), false) []).mp reader_unit, not_selfEvent_nil _ _ _⟩

/-- `epsilon_hole` refutes condition (U) on `([], headSystem)`. -/
theorem failed_unit_condition : ¬ CondU ternaryVariance ([] : List (LitT 3 Unit)) headSystem := by
  intro h
  exact (condU_iff_no_unitHole (empty_sat ternaryVariance)).mp h ((), false) [] epsilon_hole

/-- `decideCondU` rejects `([], headSystem)`. -/
theorem failed_decision :
    @decide _ (decideCondU ternaryVariance [] headSystem (empty_sat ternaryVariance)) = false :=
  @decide_eq_false _ (decideCondU ternaryVariance [] headSystem (empty_sat ternaryVariance))
    failed_unit_condition

/-- Condition (U) holds for empty systems since an empty consequent has no forbidden roots. -/
theorem empty_condition :
    CondU ternaryVariance ([] : List (LitT 3 Unit)) ([] : List (LitT 3 (Unit ⊕ Unit))) := by
  intro _ _ _ hn
  cases hn <;> simp_all

/-- `decideCondU` accepts empty systems. -/
theorem successful_decision :
    @decide _ (decideCondU ternaryVariance ([] : List (LitT 3 Unit))
      ([] : List (LitT 3 (Unit ⊕ Unit))) (empty_sat ternaryVariance)) = true :=
  (decideCondU_correct ternaryVariance [] [] (empty_sat ternaryVariance)).mpr empty_condition

/-- Nullary upper constructor bound forbidding the positive root leaf. -/
def nullaryHead : List (LitT 0 (Unit ⊕ Unit)) := [.leF (.inl ()) Fin.elim0]

/-- Even over the empty alphabet, `nullaryHead` has a unit hole at the empty word. -/
theorem nullary_epsilon_hole :
    UnitHole (fun i : Fin 0 => i.elim0) ([] : List (LitT 0 Unit)) nullaryHead ((), false) [] :=
  ⟨(targetDFA_unit ((), false) []).mp (by decide +kernel), not_selfEvent_nil _ _ _⟩

/-- `decideCondU` detects the nullary unit hole. -/
theorem nullary_failed_decision :
    @decide _ (decideCondU (fun i : Fin 0 => i.elim0) ([] : List (LitT 0 Unit))
      nullaryHead (empty_sat _)) = false := by
  rw [decide_eq_false_iff_not]
  intro h
  exact (condU_iff_no_unitHole (empty_sat _)).mp h ((), false) [] nullary_epsilon_hole

/-- `decideCondU` accepts empty systems at arity `0`. -/
theorem nullary_successful_decision :
    @decide _ (decideCondU (fun i : Fin 0 => i.elim0) ([] : List (LitT 0 Unit))
      ([] : List (LitT 0 (Unit ⊕ Unit))) (empty_sat _)) = true := by
  apply (decideCondU_correct _ _ _ _).mpr
  intro _ _ _ hn
  cases hn <;> simp_all

end DeciENSSE.Core.Mixed.UnitExamples
