import DeciENSSE.Trees.Finite
import DeciENSSE.Trees.Order
import DeciENSSE.Trees.Regular

/-! # Plain subtype entailment: four-literal syntax

The syntax and semantics of plain non-structural subtype entailment (NSSE). A plain constraint
system (`PlainConstraint`) is a finite conjunction of four kinds of flat literals (`PlainLit`):
constructor inequalities `x ≤ f(children)` and `f(children) ≤ x`, and leaf equations `x = ⊥` and
`x = ⊤`. Plain entailment asks whether `x ≤ y` holds in every solution of a constraint system
over arbitrary (`Entails`), regular (`EntailsReg`), or finite (`EntailsFin`) trees.
`DeciENSSE.NSSE` decides plain entailment as the special case of existential entailment with no
hidden variables.

## Main declarations

- `V`, `PlainLit`, `PlainConstraint`: variable indices and four-literal constraint syntax.
- `PlainLit.holds`, `PlainSat`, `PlainSatisfiable`: literal and constraint satisfaction.
- `Entails`, `EntailsReg`, `EntailsFin`: plain entailment over arbitrary, regular, and finite
  trees.
-/

namespace DeciENSSE

/-- Indexed variables of a flat constraint system. -/
abbrev V (k : ℕ) := Fin k

/-- Flat four-literal syntax for plain non-structural subtyping. -/
inductive PlainLit (n k : ℕ) where
  /-- Constructor upper bound `x ≤ f(children)`. -/
  | leF (x : V k) (children : Fin n → V k)
  /-- Constructor lower bound `f(children) ≤ x`. -/
  | fLe (children : Fin n → V k) (x : V k)
  /-- Bottom equation `x = ⊥`. -/
  | eqBot (x : V k)
  /-- Top equation `x = ⊤`. -/
  | eqTop (x : V k)

/-- A finite conjunction of plain flat literals. -/
abbrev PlainConstraint (n k : ℕ) := List (PlainLit n k)

/-- Interpret a plain literal under a variance vector and tree assignment. -/
def PlainLit.holds {n k : ℕ} (c : Fin n → Bool)
    (ρ : V k → Tree n) : PlainLit n k → Prop
  | .leF x children => Tree.Le c (ρ x) (Tree.node (ρ ∘ children))
  | .fLe children x => Tree.Le c (Tree.node (ρ ∘ children)) (ρ x)
  | .eqBot x => ρ x = Tree.bot
  | .eqTop x => ρ x = Tree.top

/-- An assignment satisfies a plain constraint system when every literal holds. -/
def PlainSat {n k : ℕ} (c : Fin n → Bool)
    (ρ : V k → Tree n) (φ : PlainConstraint n k) : Prop :=
  ∀ l ∈ φ, PlainLit.holds c ρ l

/-- The plain constraint system has a solution over arbitrary trees. -/
abbrev PlainSatisfiable {n k : ℕ} (c : Fin n → Bool) (φ : PlainConstraint n k) : Prop :=
  ∃ ρ, PlainSat c ρ φ

/-- Plain entailment over arbitrary trees: every solution of `φ` satisfies `x ≤ y`. -/
def Entails {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Prop :=
  ∀ ρ, PlainSat c ρ φ → Tree.Le c (ρ x) (ρ y)

/-- Plain entailment over regular trees (unfoldings of `RGraph n`). -/
def EntailsReg {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Prop :=
  ∀ σ : V k → RGraph n,
    PlainSat c (RGraph.unfold ∘ σ) φ →
      Tree.Le c (σ x).unfold (σ y).unfold

/-- Plain entailment over finite trees (embeddings of `FTree n`). -/
def EntailsFin {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) : Prop :=
  ∀ σ : V k → FTree n,
    PlainSat c (FTree.toTree ∘ σ) φ →
      Tree.Le c (σ x).toTree (σ y).toTree

end DeciENSSE
