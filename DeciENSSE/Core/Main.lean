import DeciENSSE.Core.Mixed.Classes.Finite
import DeciENSSE.Core.Nullary

/-! # Existential entailment for every arity

Core deciders for full-signature (`{⊥, f, ⊤}`) existential entailment at arbitrary arity and
variance over finite variable types `X` and `Z`, across arbitrary, regular, and finite trees. The
public deciders in `DeciENSSE.Main`, `DeciENSSE.Flattening`, and `DeciENSSE.Subsumption` call these
endpoints directly (and via `DeciENSSE.TopFree` for the top-free signature `{⊥, f}`).

This module performs arity dispatch: at arity `0` it uses the fast kernel-evaluable label
enumeration of `DeciENSSE.Core.Nullary`; at positive arity it uses the general decision procedures
of `DeciENSSE.Core.Mixed`.

## Main declarations

- `decideExistsEntails`, `decideExistsEntailsReg`, `decideExistsEntailsFin`: deciders for
  `ExistsEntailsT`, `ExistsEntailsTReg`, and `ExistsEntailsTFin`.
- `decideExistsEntailsIn`: unified decider indexed by `TreeClass`.
-/

namespace DeciENSSE.Core.Main

open Full

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Decide full-signature existential entailment over arbitrary trees: nullary enumeration at arity
`0`, and `Mixed.decideExistsEntails` at positive arity. -/
def decideExistsEntails (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsT c φ ψ) :=
  match n with
  | 0 => Nullary.decideExistsEntails c φ ψ
  | _ + 1 => Mixed.decideExistsEntails c φ ψ

/-- Decide full-signature existential entailment over regular trees: nullary enumeration at arity
`0`, and `Mixed.decideExistsEntailsReg` at positive arity. -/
def decideExistsEntailsReg (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsTReg c φ ψ) :=
  match n with
  | 0 => Nullary.decideExistsEntailsReg c φ ψ
  | _ + 1 => Mixed.decideExistsEntailsReg c φ ψ

/-- Decide full-signature existential entailment over finite trees: nullary enumeration at arity
`0`, and `Mixed.decideExistsEntailsFin` at positive arity. -/
def decideExistsEntailsFin (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsTFin c φ ψ) :=
  match n with
  | 0 => Nullary.decideExistsEntailsFin c φ ψ
  | _ + 1 => Mixed.decideExistsEntailsFin c φ ψ

/-- Decide full-signature existential entailment in tree class `D`, with both visible and hidden
assignments valued in `D`. -/
def decideExistsEntailsIn (D : TreeClass) (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsTIn D.Contains c φ ψ) :=
  match D with
  | .arbitrary => decideExistsEntails c φ ψ
  | .regular => @decidable_of_iff _ _
      (TreeClass.regular.existsEntailsTIn_iff_presentation c φ ψ).symm
      (decideExistsEntailsReg c φ ψ)
  | .finite => @decidable_of_iff _ _
      (TreeClass.finite.existsEntailsTIn_iff_presentation c φ ψ).symm
      (decideExistsEntailsFin c φ ψ)

end DeciENSSE.Core.Main
