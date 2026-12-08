import DeciENSSE.Examples.Horn
import DeciENSSE.Core.Mixed.Classes.Regular
import DeciENSSE.Core.Mixed.Classes.Finite

/-! # Examples for regular and finite trees

Concrete regular and finite solutions, class-transfer obligations, and regular and finite decider
checks on small instances.

## Main declarations

- `RegularMixedExamples`: regular-tree transfer and decision examples.
- `FiniteMixedExamples`: finite-tree transfer, satisfiability, and decision examples.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

namespace RegularMixedExamples

open LeafHornExamples ConditionsExamples

/-- All regular-tree transfer obligations hold on the mixed-variance ternary example. -/
theorem transfer_nonvacuous :
    SatisfiableIn Full.IsRegular ternaryVariance ternaryLit ∧
    BoundRealization Full.IsRegular ternaryVariance ternaryLit ∧
    TwoObservationRealization Full.IsRegular ternaryVariance ternaryLit ∧
    ClassExtension Full.IsRegular ternaryVariance embedded :=
  ⟨satisfiable_regular ternaryVariance DualityExamples.mixed_sat,
    regular_bound_realization ternaryVariance ternaryLit,
    (regular_bound_realization ternaryVariance ternaryLit).observations,
    regular_class_extension ternaryVariance embedded⟩

/-- `decideExistsEntailsReg` accepts the valid ternary entailment. -/
theorem ternary_positive :
    @decide _ (decideExistsEntailsReg ternaryVariance ternaryLit embedded) = true :=
  (decideExistsEntailsReg_correct _ _ _).mpr
    ((existsEntailsTReg_iff_existsEntailsT _ _ _).mpr embedded_entails)

/-- `decideExistsEntailsReg` rejects the invalid empty-antecedent variant. -/
theorem ternary_negative :
    @decide _ (decideExistsEntailsReg ternaryVariance [] embedded) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact embedded_empty_not_entails ((existsEntailsTReg_iff_existsEntailsT _ _ _).mp
    ((decideExistsEntailsReg_correct _ _ _).mp h))

/-- The contravariant unary fixed point admits a regular hidden witness. -/
theorem unary_positive :
    @decide _ (decideExistsEntailsReg (fun _ => true) []
      ([.leF (.inr ()) (fun _ => .inr ()), .fLe (fun _ => .inr ()) (.inr ())] :
        List (LitT 1 (Unit ⊕ Unit)))) = true := by
  apply (decideExistsEntailsReg_correct _ _ _).mpr
  intro _ _
  refine ⟨fun _ => RGraph.allF 1, ?_⟩
  have h := RGraph.allF_unfold_node (n := 1)
  simp [SatT, HoldsT, Function.comp_def, ← h, treeLe_refl]

/-- `decideExistsEntailsReg` accepts the valid nullary entailment. -/
theorem nullary_positive :
    @decide _ (decideExistsEntailsReg Fin.elim0
      ([.eqBot 0, .eqTop 1] : List (LitT 0 (Fin 2)))
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = true := by
  rw [Subsingleton.elim (decideExistsEntailsReg (X := Fin 2) (Z := Unit) Fin.elim0 _ _)
    (Nullary.decideExistsEntailsReg _ _ _)]
  decide +kernel

/-- `decideExistsEntailsReg` rejects the invalid nullary entailment. -/
theorem nullary_negative :
    @decide _ (decideExistsEntailsReg Fin.elim0 []
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = false := by
  rw [Subsingleton.elim (decideExistsEntailsReg (X := Fin 2) (Z := Unit) Fin.elim0 _ _)
    (Nullary.decideExistsEntailsReg _ _ _)]
  decide +kernel

end RegularMixedExamples

namespace FiniteMixedExamples

open LeafHornExamples ConditionsExamples

/-- `ternaryLit` is finitely satisfiable. -/
theorem mixed_finite : SatFin ternaryVariance ternaryLit :=
  ⟨fun _ => Tree.bot, fun _ => ⟨FTree.bot, rfl⟩, by simp [SatT, HoldsT, ternaryLit]⟩

/-- `embedded` is finitely satisfiable. -/
theorem embedded_finite : SatFin ternaryVariance embedded :=
  ⟨fun _ => Tree.bot, fun _ => ⟨FTree.bot, rfl⟩, by simp [SatT, HoldsT, embedded]⟩

/-- All finite-tree transfer obligations hold on the mixed-variance ternary example. -/
theorem transfer_nonvacuous :
    SatFin ternaryVariance ternaryLit ∧ BoundRealization IsFinite ternaryVariance ternaryLit ∧
    TwoObservationRealization IsFinite ternaryVariance ternaryLit ∧
    ClassExtension IsFinite ternaryVariance embedded :=
  ⟨mixed_finite, finite_bound_realization ternaryVariance ternaryLit mixed_finite,
    (finite_bound_realization ternaryVariance ternaryLit mixed_finite).observations,
    finite_class_extension embedded_finite⟩

/-- The no-joint-parity ternary entailment holds in all three tree classes. -/
theorem ternary_all_classes :
    ExistsEntailsT ternaryVariance ternaryLit embedded ∧
    ExistsEntailsTReg ternaryVariance ternaryLit embedded ∧
    ExistsEntailsTFin ternaryVariance ternaryLit embedded :=
  ⟨embedded_entails, (existsEntailsTReg_iff_existsEntailsT _ _ _).mpr embedded_entails,
    (existsEntailsTFin_iff_not_satFin_or _ _ _).mpr (Or.inr ⟨embedded_finite, embedded_entails⟩)⟩

/-- The ternary example admits no joint parity assignment. -/
theorem ternary_no_joint_parity : ¬ ∃ s : Bool ⊕ Unit → Bool,
    ∀ i : Fin 3, s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) :=
  embedded_no_joint_parity

/-- `decideExistsEntailsFin` accepts the valid ternary entailment. -/
theorem ternary_positive :
    @decide _ (decideExistsEntailsFin ternaryVariance ternaryLit embedded) = true :=
  (decideExistsEntailsFin_correct _ _ _).mpr ternary_all_classes.2.2

/-- `decideExistsEntailsFin` rejects the invalid empty-antecedent variant. -/
theorem ternary_negative :
    @decide _ (decideExistsEntailsFin ternaryVariance [] embedded) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have he := (existsEntailsTFin_iff_not_satFin_or _ _ _).mp
    ((decideExistsEntailsFin_correct _ _ _).mp h)
  rcases he with hn | ⟨_, he⟩
  · exact hn ⟨fun _ => Tree.bot, fun _ => ⟨FTree.bot, rfl⟩, by simp [SatT]⟩
  · exact embedded_empty_not_entails he

/-- `decideExistsEntailsFin` rejects the contravariant unary fixed point. -/
theorem unary_negative :
    @decide _ (decideExistsEntailsFin (fun _ => true) []
      ([.leF (.inr ()) (fun _ => .inr ()), .fLe (fun _ => .inr ()) (.inr ())] :
        List (LitT 1 (Unit ⊕ Unit)))) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have he := (decideExistsEntailsFin_correct _ _ _).mp h
  obtain ⟨σ, hs⟩ := he (fun _ => FTree.bot) (by simp [SatT])
  have hlo := hs (.leF (.inr ()) (fun _ => .inr ())) (by simp)
  have hhi := hs (.fLe (fun _ => .inr ()) (.inr ())) (by simp)
  have hfix : σ () = FTree.node (fun _ => σ ()) :=
    FTree.toTree_injective (treeLe_antisymm hlo hhi)
  have hh := FTree.height_child_lt (fun _ : Fin 1 => σ ()) 0
  rw [← hfix] at hh
  exact Nat.lt_irrefl _ hh

/-- `decideExistsEntailsFin` accepts the valid nullary entailment. -/
theorem nullary_positive :
    @decide _ (decideExistsEntailsFin Fin.elim0
      ([.eqBot 0, .eqTop 1] : List (LitT 0 (Fin 2)))
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = true := by
  rw [Subsingleton.elim (decideExistsEntailsFin (X := Fin 2) (Z := Unit) Fin.elim0 _ _)
    (Nullary.decideExistsEntailsFin _ _ _)]
  decide +kernel

/-- `decideExistsEntailsFin` rejects the invalid nullary entailment. -/
theorem nullary_negative :
    @decide _ (decideExistsEntailsFin Fin.elim0 []
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = false := by
  rw [Subsingleton.elim (decideExistsEntailsFin (X := Fin 2) (Z := Unit) Fin.elim0 _ _)
    (Nullary.decideExistsEntailsFin _ _ _)]
  decide +kernel

/-- `decideSatFin` accepts the satisfiable nullary system. -/
theorem nullary_sat_positive :
    @decide _ (decideSatFin Fin.elim0 ([.eqBot 0, .eqTop 1] : List (LitT 0 (Fin 2)))) = true := by
  decide +kernel

/-- `decideSatFin` rejects contradictory nullary leaf equations. -/
theorem nullary_sat_negative :
    @decide _ (decideSatFin Fin.elim0 [.eqBot (), .eqTop ()]) = false := by
  decide +kernel

/-- `decideSatFin` accepts the mixed-variance ternary system. -/
theorem ternary_sat_positive :
    @decide _ (decideSatFin ternaryVariance ternaryLit) = true :=
  (decideSatFin_correct _ _).mpr mixed_finite

end FiniteMixedExamples

end DeciENSSE.Core.Mixed
