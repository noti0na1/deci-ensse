import DeciENSSE.Core.Mixed.Classes.FinitePinning
import DeciENSSE.Core.Mixed.Classes.Regular
import DeciENSSE.Core.Mixed.Classes.SignSelection

/-! # Finite realization and entailment

Finite bound pinning (`exists_finite_sat_groundBounds`) discharges both finite observation
realization (`finite_bound_realization`) and finite class extension (`finite_class_extension`).
Consequently, finite-tree existential entailment reduces to finite satisfiability of `φ` and `ψ`
(decided by `decideSatFin` on the signed translation) together with arbitrary-tree entailment
(`existsEntailsTFin_iff_not_satFin_or`), giving the computable decider `decideExistsEntailsFin`.

## Main declarations

- `decideSatFin`, `decideSatFin_correct`: executable finite satisfiability under variance `c`.
- `finite_bound_realization`, `finite_class_extension`: transfer obligations for finite trees.
- `existsEntailsTFin_iff_not_satFin_or`: reduction of finite entailment to finite satisfiability and
  arbitrary entailment.
- `decideExistsEntailsFin`, `decideExistsEntailsFin_correct`: computable finite-tree decider.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ}

/-- Executable finite satisfiability at every arity: absence of label clashes and cycle clashes in
`Full.signed c χ`. -/
def decideSatFin {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin n → Bool) (χ : List (LitT n V)) : Decidable (SatFin c χ) :=
  decidable_of_iff (SignSelection.satFinB c χ = true)
    ((SignSelection.satFinB_iff c χ).trans (satFin_iff_exists c χ).symm)

/-- Every finitely satisfiable system realizes every jointly satisfiable list of ground bounds
finitely. -/
theorem finite_bound_realization {V : Type*} (c : Fin n → Bool)
    (χ : List (LitT n V)) (hf : SatFin c χ) : BoundRealization IsFinite c χ :=
  exists_finite_sat_groundBounds c χ hf

/-- Pinning both lower and upper ground bounds on every visible variable keeps any finite visible
tuple fixed while choosing finite hidden witnesses. -/
theorem finite_class_extension {X Z : Type*} {c : Fin n → Bool} [Fintype X]
    {ψ : List (LitT n (X ⊕ Z))} (hf : SatFin c ψ) :
    ClassExtension IsFinite c ψ := by
  classical
  intro ρ hρ he
  choose g hg using hρ
  let B : List (GroundBound n (X ⊕ Z)) :=
    Finset.univ.toList.flatMap fun x => [⟨.inl x, true, g x⟩, ⟨.inl x, false, g x⟩]
  obtain ⟨σ, hσ⟩ := he
  have hb : ∀ b ∈ B, b.Holds c (Sum.elim ρ σ) := by
    simp only [B, List.forall_mem_flatMap]
    intro x _
    simp [GroundBound.Holds, hg, treeLe_refl]
  obtain ⟨τ, hc, ht, hbτ⟩ := finite_bound_realization c ψ hf B ⟨_, hσ, hb⟩
  have hv (x : X) : τ (.inl x) = ρ x := by
    have hlo := hbτ ⟨.inl x, true, g x⟩ (by simp [B])
    have hhi := hbτ ⟨.inl x, false, g x⟩ (by simp [B])
    change Tree.Le c (g x).toTree (τ (.inl x)) at hlo
    change Tree.Le c (τ (.inl x)) (g x).toTree at hhi
    rw [hg x] at hlo hhi
    exact treeLe_antisymm hhi hlo
  refine ⟨fun z => τ (.inr z), fun z => hc (.inr z), ?_⟩
  have heq : Sum.elim ρ (fun z => τ (.inr z)) = τ := by
    funext v
    cases v with
    | inl x => exact (hv x).symm
    | inr z => rfl
  rwa [heq]

/-- Finite-tree existential entailment holds if and only if either `φ` has no finite solution, or
`ψ` has a finite solution and `φ` entails `ψ` over arbitrary trees. -/
theorem existsEntailsTFin_iff_not_satFin_or {X Z : Type*} [Fintype X]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTFin c φ ψ ↔ ¬ SatFin c φ ∨ (SatFin c ψ ∧ ExistsEntailsT c φ ψ) :=
  existsEntailsTFin_iff_of_transfer (fun hf => (finite_bound_realization c φ hf).observations)
    (fun hf => finite_class_extension hf)

/-- Computable decision procedure for full-signature existential entailment over finite trees. -/
def decideExistsEntailsFin {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsTFin c φ ψ) :=
  letI := decideSatFin c φ
  letI := decideSatFin c ψ
  letI := decideExistsEntails c φ ψ
  decidable_of_iff _ (existsEntailsTFin_iff_not_satFin_or c φ ψ).symm

/-- `decideSatFin` returns `true` if and only if `SatFin c χ` holds. -/
theorem decideSatFin_correct {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin n → Bool) (χ : List (LitT n V)) :
    @decide _ (decideSatFin c χ) = true ↔ SatFin c χ :=
  @decide_eq_true_iff _ (decideSatFin c χ)

/-- `decideExistsEntailsFin` returns `true` if and only if `ExistsEntailsTFin c φ ψ` holds. -/
theorem decideExistsEntailsFin_correct {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    @decide _ (decideExistsEntailsFin c φ ψ) = true ↔ ExistsEntailsTFin c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsFin c φ ψ)

end DeciENSSE.Core.Mixed
