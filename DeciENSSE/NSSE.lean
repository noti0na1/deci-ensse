import DeciENSSE.Main

/-! # Plain subtype entailment as existential entailment

Plain subtype entailment `φ ⊨ x ≤ y` is existential entailment with no hidden variables and
consequent `x ≤ y` (`query`). The reductions below turn the existential deciders of
`DeciENSSE.Main` directly into deciders for `Entails`, `EntailsReg`, and `EntailsFin` from
`DeciENSSE.NSSE.Basic`, as well as covariant plain entailment over top-free trees using `bfQuery`.

## Main declarations

- `nsse_iff_ensse`, `nsseReg_iff_ensseReg`, `nsseFin_iff_ensseFin`: full-signature plain
  entailment as zero-hidden-variable existential entailment.
- `decideEntails`, `decideEntailsReg`, `decideEntailsFin`: full-signature plain deciders.
- `nsseTopFree_iff_ensseTopFree`, `nsseTopFreeReg_iff_ensseTopFreeReg`,
  `nsseTopFreeFin_iff_ensseTopFreeFin`: top-free plain entailment reductions.
- `decideEntailsTopFree`, `decideEntailsTopFreeReg`, `decideEntailsTopFreeFin`: top-free
  covariant plain deciders.
- `decideEntails*_correct`: soundness and completeness of all six deciders.
-/

namespace DeciENSSE

/-! ## Full signature `{⊥, f, ⊤}` -/

/-- Plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsse_iff_ensse {n k : ℕ} (c : Fin n → Bool) (φ : PlainConstraint n k) (x y : V k) :
    Entails c φ x y ↔ ExistsEntails (h := 0) c (liftConstraint φ) (query x y) := by
  simp only [Entails, ExistsEntails, sat_lift, sat_query, exists_const]

/-- Regular plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsseReg_iff_ensseReg {n k : ℕ} (c : Fin n → Bool) (φ : PlainConstraint n k) (x y : V k) :
    EntailsReg c φ x y ↔ ExistsEntailsReg (h := 0) c (liftConstraint φ) (query x y) := by
  simp only [EntailsReg, ExistsEntailsReg, sat_lift, sat_query, Function.comp_apply, exists_const]

/-- Finite plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsseFin_iff_ensseFin {n k : ℕ} (c : Fin n → Bool) (φ : PlainConstraint n k) (x y : V k) :
    EntailsFin c φ x y ↔ ExistsEntailsFin (h := 0) c (liftConstraint φ) (query x y) := by
  simp only [EntailsFin, ExistsEntailsFin, sat_lift, sat_query, Function.comp_apply, exists_const]

/-- Decide arbitrary-tree plain subtype entailment via existential entailment. -/
@[instance_reducible] def decideEntails {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Decidable (Entails c φ x y) :=
  letI := decideExistsEntails (h := 0) c (liftConstraint φ) (query x y)
  decidable_of_iff _ (nsse_iff_ensse c φ x y).symm

/-- `decideEntails` returns `true` if and only if arbitrary-tree plain entailment holds. -/
theorem decideEntails_correct {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) :
    @decide _ (decideEntails c φ x y) = true ↔ Entails c φ x y :=
  @decide_eq_true_iff _ (decideEntails c φ x y)

/-- Decide regular-tree plain subtype entailment via existential entailment. -/
@[instance_reducible] def decideEntailsReg {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Decidable (EntailsReg c φ x y) :=
  letI := decideExistsEntailsReg (h := 0) c (liftConstraint φ) (query x y)
  decidable_of_iff _ (nsseReg_iff_ensseReg c φ x y).symm

/-- `decideEntailsReg` returns `true` if and only if regular-tree plain entailment holds. -/
theorem decideEntailsReg_correct {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) :
    @decide _ (decideEntailsReg c φ x y) = true ↔ EntailsReg c φ x y :=
  @decide_eq_true_iff _ (decideEntailsReg c φ x y)

/-- Decide finite-tree plain subtype entailment via existential entailment. -/
@[instance_reducible] def decideEntailsFin {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Decidable (EntailsFin c φ x y) :=
  letI := decideExistsEntailsFin (h := 0) c (liftConstraint φ) (query x y)
  decidable_of_iff _ (nsseFin_iff_ensseFin c φ x y).symm

/-- `decideEntailsFin` returns `true` if and only if finite-tree plain entailment holds. -/
theorem decideEntailsFin_correct {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) :
    @decide _ (decideEntailsFin c φ x y) = true ↔ EntailsFin c φ x y :=
  @decide_eq_true_iff _ (decideEntailsFin c φ x y)

/-! ## Top-free signature `{⊥, f}` -/

/-- Top-free plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsseTopFree_iff_ensseTopFree {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    EntailsTopFree φ x y ↔ ExistsEntailsTopFree (h := 0) φ (bfQuery x y) := by
  simp only [EntailsTopFree, ExistsEntailsTopFree, bfSat_query, IsEmpty.forall_iff, true_and,
    exists_const]

/-- Top-free regular plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsseTopFreeReg_iff_ensseTopFreeReg {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    EntailsTopFreeReg φ x y ↔ ExistsEntailsTopFreeReg (h := 0) φ (bfQuery x y) := by
  simp only [EntailsTopFreeReg, ExistsEntailsTopFreeReg, bfSat_query, Function.comp_apply,
    IsEmpty.forall_iff, true_and, exists_const]

/-- Top-free finite plain subtype entailment is existential entailment with no hidden variables. -/
theorem nsseTopFreeFin_iff_ensseTopFreeFin {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    EntailsTopFreeFin φ x y ↔ ExistsEntailsTopFreeFin (h := 0) φ (bfQuery x y) := by
  simp only [EntailsTopFreeFin, ExistsEntailsTopFreeFin, bfSat_query, Function.comp_apply,
    IsEmpty.forall_iff, true_and, exists_const]

/-- Decide top-free covariant plain subtype entailment over arbitrary trees. -/
@[instance_reducible] def decideEntailsTopFree {n k : ℕ} (φ : BFConstraint n k)
    (x y : V k) : Decidable (EntailsTopFree φ x y) :=
  letI := decideExistsEntailsTopFree (h := 0) φ (bfQuery x y)
  decidable_of_iff _ (nsseTopFree_iff_ensseTopFree φ x y).symm

/-- `decideEntailsTopFree` returns `true` if and only if top-free arbitrary-tree entailment
holds. -/
theorem decideEntailsTopFree_correct {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    @decide _ (decideEntailsTopFree φ x y) = true ↔ EntailsTopFree φ x y :=
  @decide_eq_true_iff _ (decideEntailsTopFree φ x y)

/-- Decide top-free covariant plain subtype entailment over regular trees. -/
@[instance_reducible] def decideEntailsTopFreeReg {n k : ℕ} (φ : BFConstraint n k)
    (x y : V k) : Decidable (EntailsTopFreeReg φ x y) :=
  letI := decideExistsEntailsTopFreeReg (h := 0) φ (bfQuery x y)
  decidable_of_iff _ (nsseTopFreeReg_iff_ensseTopFreeReg φ x y).symm

/-- `decideEntailsTopFreeReg` returns `true` if and only if top-free regular-tree entailment
holds. -/
theorem decideEntailsTopFreeReg_correct {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    @decide _ (decideEntailsTopFreeReg φ x y) = true ↔ EntailsTopFreeReg φ x y :=
  @decide_eq_true_iff _ (decideEntailsTopFreeReg φ x y)

/-- Decide top-free covariant plain subtype entailment over finite trees. -/
@[instance_reducible] def decideEntailsTopFreeFin {n k : ℕ} (φ : BFConstraint n k)
    (x y : V k) : Decidable (EntailsTopFreeFin φ x y) :=
  letI := decideExistsEntailsTopFreeFin (h := 0) φ (bfQuery x y)
  decidable_of_iff _ (nsseTopFreeFin_iff_ensseTopFreeFin φ x y).symm

/-- `decideEntailsTopFreeFin` returns `true` if and only if top-free finite-tree entailment
holds. -/
theorem decideEntailsTopFreeFin_correct {n k : ℕ} (φ : BFConstraint n k) (x y : V k) :
    @decide _ (decideEntailsTopFreeFin φ x y) = true ↔ EntailsTopFreeFin φ x y :=
  @decide_eq_true_iff _ (decideEntailsTopFreeFin φ x y)

end DeciENSSE
