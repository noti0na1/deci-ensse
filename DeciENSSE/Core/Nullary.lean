import DeciENSSE.Support.Nullary
import DeciENSSE.TreeClass

/-! # Existential entailment at arity zero

At arity zero, every tree is determined by its root label `⊥`, `f()`, or `⊤`, and the order for the
unique empty variance agrees with the label order `⊥ < f < ⊤`. Every nullary tree is both finite
and regular, so all three tree classes coincide (`existsEntailsTIn_iff`), and existential
entailment reduces to finite enumeration of root-label valuations (`existsEntailsT_iff_labels`),
which is fast enough to evaluate directly in the kernel. `DeciENSSE.Core.Main` dispatches arity-zero
calls to these deciders.

## Main declarations

- `holdsLabelB`, `satLabelB`, `entailsLabelB`: Boolean evaluation of literals, conjunctions, and
  entailment on root-label valuations.
- `existsEntailsT_iff_labels`: equivalence with root-label entailment.
- `existsEntailsTIn_iff`, `existsEntailsTReg_iff`, `existsEntailsTFin_iff`: coincidence of
  arbitrary, regular, and finite entailment at arity zero.
- `decideExistsEntails`, `decideExistsEntailsReg`, `decideExistsEntailsFin`,
  `decideExistsEntails_agrees`: computable nullary deciders.
-/

namespace DeciENSSE.Core.Nullary

open Core.Full
open Support.Nullary (ofSym ofSym_bot ofSym_top ofSym_surjective treeLe_zero_iff
  unfold_zero_surjective toTree_zero_surjective)

variable {V X Z : Type*}

/-! ## Root-label evaluation -/

/-- Evaluate a nullary full-signature literal on a root-label valuation. -/
def holdsLabelB (ρ : V → Sym) : LitT 0 V → Bool
  | .le u v => decide (ρ u ≤ ρ v)
  | .fLe _ u => decide (Sym.f ≤ ρ u)
  | .leF u _ => decide (ρ u ≤ Sym.f)
  | .eqBot u => decide (ρ u = Sym.bot)
  | .eqTop u => decide (ρ u = Sym.top)

/-- Evaluate a conjunction of nullary literals on a root-label valuation. -/
def satLabelB (ρ : V → Sym) (χ : List (LitT 0 V)) : Bool := χ.all (holdsLabelB ρ)

/-- Root-label evaluation agrees with tree satisfaction under `ofSym`. -/
theorem holdsT_ofSym_iff (c : Fin 0 → Bool) (ρ : V → Sym) (l : LitT 0 V) :
    HoldsT c (ofSym ∘ ρ) l ↔ holdsLabelB ρ l = true := by
  cases l <;>
    simp [HoldsT, holdsLabelB, Function.comp_def, treeLe_zero_iff, ← ofSym_bot, ← ofSym_top]

/-- Conjunction evaluation on root labels agrees with `SatT`. -/
theorem satT_ofSym_iff (c : Fin 0 → Bool) (ρ : V → Sym) (χ : List (LitT 0 V)) :
    SatT c (ofSym ∘ ρ) χ ↔ satLabelB ρ χ = true := by
  simp only [SatT, satLabelB, List.all_eq_true, holdsT_ofSym_iff]

/-- Nullary existential entailment reduces to root-label valuations. -/
theorem existsEntailsT_iff_labels (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    ExistsEntailsT c φ ψ ↔
      ∀ ρ : X → Sym, satLabelB ρ φ = true →
        ∃ σ : Z → Sym, satLabelB (Sum.elim ρ σ) ψ = true := by
  have hC : (fun _ : Tree 0 => True) = fun t => True ∧ ∃ s, ofSym s = t :=
    funext fun t => by simp [ofSym_surjective t]
  rw [ExistsEntailsT, hC, existsEntailsTIn_presentation_iff]
  simp only [implies_true, true_implies, true_and, ← Sum.comp_elim, satT_ofSym_iff]

/-- Every nullary tree belongs to all three tree classes (arbitrary, regular, and finite). -/
theorem contains_zero (D : TreeClass) (t : Tree 0) : D.Contains t := by
  cases D
  exacts [trivial, unfold_zero_surjective t, toTree_zero_surjective t]

/-- At arity zero, entailment in every tree class coincides with arbitrary-tree entailment. -/
theorem existsEntailsTIn_iff (D : TreeClass) (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    ExistsEntailsTIn D.Contains c φ ψ ↔ ExistsEntailsT c φ ψ := by
  simp [ExistsEntailsTIn, ExistsEntailsT, contains_zero]

/-- At arity zero, regular-tree entailment coincides with arbitrary-tree entailment. -/
theorem existsEntailsTReg_iff (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    ExistsEntailsTReg c φ ψ ↔ ExistsEntailsT c φ ψ :=
  (TreeClass.regular.existsEntailsTIn_iff_presentation c φ ψ).symm.trans
    (existsEntailsTIn_iff .regular c φ ψ)

/-- At arity zero, finite-tree entailment coincides with arbitrary-tree entailment. -/
theorem existsEntailsTFin_iff (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    ExistsEntailsTFin c φ ψ ↔ ExistsEntailsT c φ ψ :=
  (TreeClass.finite.existsEntailsTIn_iff_presentation c φ ψ).symm.trans
    (existsEntailsTIn_iff .finite c φ ψ)

/-! ## Deciders -/

section Deciders

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Executable Boolean test for nullary existential entailment by root-label enumeration. -/
def entailsLabelB (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) : Bool :=
  decide (∀ ρ : X → Sym, satLabelB ρ φ = true →
    ∃ σ : Z → Sym, satLabelB (Sum.elim ρ σ) ψ = true)

/-- `entailsLabelB` decides nullary existential entailment. -/
theorem entailsLabelB_iff (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    entailsLabelB φ ψ = true ↔ ExistsEntailsT c φ ψ := by
  simpa only [entailsLabelB, decide_eq_true_eq] using (existsEntailsT_iff_labels c φ ψ).symm

/-- Decide nullary existential entailment over arbitrary trees by label enumeration. -/
def decideExistsEntails (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) : Decidable (ExistsEntailsT c φ ψ) :=
  decidable_of_iff _ (entailsLabelB_iff c φ ψ)

/-- Decide nullary existential entailment over regular trees by label enumeration. -/
def decideExistsEntailsReg (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) : Decidable (ExistsEntailsTReg c φ ψ) :=
  decidable_of_iff _ ((entailsLabelB_iff c φ ψ).trans (existsEntailsTReg_iff c φ ψ).symm)

/-- Decide nullary existential entailment over finite trees by label enumeration. -/
def decideExistsEntailsFin (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) : Decidable (ExistsEntailsTFin c φ ψ) :=
  decidable_of_iff _ ((entailsLabelB_iff c φ ψ).trans (existsEntailsTFin_iff c φ ψ).symm)

/-- Any decision procedure for nullary existential entailment yields the same Boolean result. -/
theorem decideExistsEntails_agrees (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z)))
    (d : Decidable (ExistsEntailsT c φ ψ)) :
    @decide _ (decideExistsEntails c φ ψ) = @decide _ d := by
  congr 1

end Deciders

end DeciENSSE.Core.Nullary
