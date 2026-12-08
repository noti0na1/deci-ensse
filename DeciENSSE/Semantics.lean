import DeciENSSE.NSSE.Basic

/-! # Public existential entailment semantics

Existential entailment `φ ⊨ ∃ z̄. ψ` holds when every solution of the antecedent `φ` extends, via
some choice of trees for the hidden variables `z̄`, to a solution of the consequent `ψ`. The
antecedent ranges over `k` visible variables `V k`, and the consequent ranges over `V (k + h)`,
with visible variables first (`Fin.castAdd h x`) followed by `h` hidden variables
(`Fin.natAdd k z`). Variance `false` denotes covariance.

Two signatures are treated:
- The full signature `{⊥, f, ⊤}`, where the constructor `f` has arbitrary variance
  `c : Fin n → Bool`.
- The top-free signature `{⊥, f}`, where `f` is covariant, trees carry no `⊤` label (`TopFree`),
  and both visible and hidden assignments range over top-free trees. Its syntax uses the prefix
  `BF` (for `⊥` and `f`), and its semantics uses the suffix `TopFree`.

Each signature is interpreted over arbitrary trees, regular trees (unfoldings of `RGraph n`), and
finite trees (images of `FTree n`), with visible and hidden assignments in the same class. Plain
subtype entailment `φ ⊨ x ≤ y` is the special case with no hidden variables and consequent
`x ≤ y` (`liftConstraint`, `query`, and `bfQuery`).

## Main declarations

- `ELit`, `EConstraint`, `ESat`, `join`: full-signature flat syntax and satisfaction.
- `ExistsEntails`, `ExistsEntailsReg`, `ExistsEntailsFin`: full-signature existential entailment.
- `BFLit`, `BFConstraint`, `TopFree`, `BFSat`: syntax and satisfaction over `{⊥, f}`.
- `ExistsEntailsTopFree`, `ExistsEntailsTopFreeReg`, `ExistsEntailsTopFreeFin`: existential
  entailment over top-free trees.
- `liftConstraint`, `query`, `sat_lift`, `sat_query`: plain entailment as a zero-hidden-variable
  query.
- `bfQuery`, `bfSat_query`, `EntailsTopFree`, `EntailsTopFreeReg`, `EntailsTopFreeFin`: plain
  covariant entailment over top-free trees.
-/

namespace DeciENSSE

/-! ## The full signature `{⊥, f, ⊤}` -/

/-- Flat literals over `{⊥, f, ⊤}`, including variable inequalities. -/
inductive ELit (n k : ℕ) where
  /-- The variable inequality `x ≤ y`. -/
  | le (x y : V k)
  /-- The upper bound `x ≤ f(a)`. -/
  | leF (x : V k) (a : Fin n → V k)
  /-- The lower bound `f(a) ≤ x`. -/
  | fLe (a : Fin n → V k) (x : V k)
  /-- The leaf equation `x = ⊥`. -/
  | eqBot (x : V k)
  /-- The leaf equation `x = ⊤`. -/
  | eqTop (x : V k)

/-- A finite conjunction of full-signature flat literals. -/
abbrev EConstraint (n k : ℕ) := List (ELit n k)

/-- Satisfaction of a full-signature literal under assignment `ρ` and variance `c`. -/
def ELit.holds {n k : ℕ} (c : Fin n → Bool) (ρ : V k → Tree n) : ELit n k → Prop
  | .le x y => Tree.Le c (ρ x) (ρ y)
  | .leF x a => Tree.Le c (ρ x) (Tree.node (ρ ∘ a))
  | .fLe a x => Tree.Le c (Tree.node (ρ ∘ a)) (ρ x)
  | .eqBot x => ρ x = Tree.bot
  | .eqTop x => ρ x = Tree.top

/-- Satisfaction of a conjunction of full-signature literals. -/
def ESat {n k : ℕ} (c : Fin n → Bool) (ρ : V k → Tree n) (φ : EConstraint n k) : Prop :=
  ∀ l ∈ φ, l.holds c ρ

/-- Combine visible and hidden assignments in order on `V (k + h)`. -/
def join {k h : ℕ} {A : Type*} (ρ : V k → A) (σ : V h → A) : V (k + h) → A :=
  Fin.addCases ρ σ

/-- Full-signature existential entailment over arbitrary trees. -/
def ExistsEntails {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Prop :=
  ∀ ρ, ESat c ρ φ → ∃ σ : V h → Tree n, ESat c (join ρ σ) ψ

/-- Full-signature existential entailment over regular trees. -/
def ExistsEntailsReg {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Prop :=
  ∀ ρ : V k → RGraph n, ESat c (RGraph.unfold ∘ ρ) φ →
    ∃ σ : V h → RGraph n, ESat c (join (RGraph.unfold ∘ ρ) (RGraph.unfold ∘ σ)) ψ

/-- Full-signature existential entailment over finite trees. -/
def ExistsEntailsFin {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Prop :=
  ∀ ρ : V k → FTree n, ESat c (FTree.toTree ∘ ρ) φ →
    ∃ σ : V h → FTree n, ESat c (join (FTree.toTree ∘ ρ) (FTree.toTree ∘ σ)) ψ

/-! ## The top-free signature `{⊥, f}` -/

/-- Flat literals over `{⊥, f}` (prefix `BF`, for `⊥` and `f`), without the `⊤` constant. -/
inductive BFLit (n k : ℕ) where
  /-- The variable inequality `x ≤ y`. -/
  | le (x y : V k)
  /-- The upper bound `x ≤ f(a)`. -/
  | leF (x : V k) (a : Fin n → V k)
  /-- The lower bound `f(a) ≤ x`. -/
  | fLe (a : Fin n → V k) (x : V k)
  /-- The leaf equation `x = ⊥`. -/
  | eqBot (x : V k)

/-- A finite conjunction of literals over `{⊥, f}`. -/
abbrev BFConstraint (n k : ℕ) := List (BFLit n k)

/-- Embed a literal over `{⊥, f}` into the full signature. -/
def BFLit.toELit {n k : ℕ} : BFLit n k → ELit n k
  | .le x y => .le x y
  | .leF x a => .leF x a
  | .fLe a x => .fLe a x
  | .eqBot x => .eqBot x

/-- A tree is top-free when no path carries the label `⊤`. -/
def TopFree {n : ℕ} (t : Tree n) : Prop :=
  ∀ w, t.fn w ≠ some Sym.top

/-- Covariant satisfaction of a conjunction over `{⊥, f}`. -/
def BFSat {n k : ℕ} (ρ : V k → Tree n) (φ : BFConstraint n k) : Prop :=
  ESat (fun _ => false) ρ (φ.map BFLit.toELit)

/-- Covariant existential entailment over arbitrary top-free trees. -/
def ExistsEntailsTopFree {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Prop :=
  ∀ ρ, (∀ x, TopFree (ρ x)) → BFSat ρ φ →
    ∃ σ : V h → Tree n, (∀ z, TopFree (σ z)) ∧ BFSat (join ρ σ) ψ

/-- Covariant existential entailment over regular top-free trees. -/
def ExistsEntailsTopFreeReg {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Prop :=
  ∀ ρ : V k → RGraph n,
    (∀ x, TopFree (ρ x).unfold) → BFSat (RGraph.unfold ∘ ρ) φ →
    ∃ σ : V h → RGraph n,
      (∀ z, TopFree (σ z).unfold) ∧ BFSat (join (RGraph.unfold ∘ ρ) (RGraph.unfold ∘ σ)) ψ

/-- Covariant existential entailment over finite top-free trees. -/
def ExistsEntailsTopFreeFin {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Prop :=
  ∀ ρ : V k → FTree n,
    (∀ x, TopFree (ρ x).toTree) → BFSat (FTree.toTree ∘ ρ) φ →
    ∃ σ : V h → FTree n,
      (∀ z, TopFree (σ z).toTree) ∧ BFSat (join (FTree.toTree ∘ ρ) (FTree.toTree ∘ σ)) ψ

/-! ## Plain entailment as a query -/

/-- Embed a plain subtype literal into the full existential syntax. -/
def PlainLit.toELit {n k : ℕ} : PlainLit n k → ELit n k
  | .leF x a => .leF x a
  | .fLe a x => .fLe a x
  | .eqBot x => .eqBot x
  | .eqTop x => .eqTop x

/-- Embed a plain subtype conjunction into the full existential syntax. -/
def liftConstraint {n k : ℕ} (φ : PlainConstraint n k) : EConstraint n k :=
  φ.map PlainLit.toELit

/-- A visible inequality `x ≤ y` formulated as a consequent with no hidden variables. -/
def query {n k : ℕ} (x y : V k) : EConstraint n (k + 0) :=
  [.le (Fin.castAdd 0 x) (Fin.castAdd 0 y)]

/-- Embedding a plain conjunction preserves satisfaction. -/
@[simp] theorem sat_lift {n k : ℕ} (c : Fin n → Bool) (ρ : V k → Tree n)
    (φ : PlainConstraint n k) : ESat c ρ (liftConstraint φ) ↔ PlainSat c ρ φ := by
  have hl (l : PlainLit n k) : (PlainLit.toELit l).holds c ρ ↔ l.holds c ρ := by
    cases l <;> rfl
  simp [ESat, liftConstraint, PlainSat, hl]

/-- A query holds if and only if its visible inequality holds. -/
@[simp] theorem sat_query {n k : ℕ} (c : Fin n → Bool) (ρ : V k → Tree n)
    (σ : V 0 → Tree n) (x y : V k) :
    ESat c (join ρ σ) (query x y) ↔ Tree.Le c (ρ x) (ρ y) := by
  simp only [ESat, query, List.mem_singleton, forall_eq, ELit.holds, join, Fin.addCases_left]

/-- A visible inequality `x ≤ y` over `{⊥, f}` with no hidden variables. -/
def bfQuery {n k : ℕ} (x y : V k) : BFConstraint n (k + 0) :=
  [.le (Fin.castAdd 0 x) (Fin.castAdd 0 y)]

/-- A top-free query holds if and only if its covariant visible inequality holds. -/
@[simp] theorem bfSat_query {n k : ℕ} (ρ : V k → Tree n) (σ : V 0 → Tree n) (x y : V k) :
    BFSat (join ρ σ) (bfQuery x y) ↔ Tree.Le (fun _ => false) (ρ x) (ρ y) := by
  simp only [BFSat, bfQuery, List.map_cons, List.map_nil, BFLit.toELit, ESat,
    List.mem_singleton, forall_eq, ELit.holds, join, Fin.addCases_left]

/-- Plain covariant subtype entailment over arbitrary top-free trees. -/
def EntailsTopFree {n k : ℕ} (φ : BFConstraint n k) (x y : V k) : Prop :=
  ∀ ρ, (∀ v, TopFree (ρ v)) → BFSat ρ φ → Tree.Le (fun _ => false) (ρ x) (ρ y)

/-- Plain covariant subtype entailment over regular top-free trees. -/
def EntailsTopFreeReg {n k : ℕ} (φ : BFConstraint n k) (x y : V k) : Prop :=
  ∀ ρ : V k → RGraph n,
    (∀ v, TopFree (ρ v).unfold) → BFSat (RGraph.unfold ∘ ρ) φ →
    Tree.Le (fun _ => false) (ρ x).unfold (ρ y).unfold

/-- Plain covariant subtype entailment over finite top-free trees. -/
def EntailsTopFreeFin {n k : ℕ} (φ : BFConstraint n k) (x y : V k) : Prop :=
  ∀ ρ : V k → FTree n,
    (∀ v, TopFree (ρ v).toTree) → BFSat (FTree.toTree ∘ ρ) φ →
    Tree.Le (fun _ => false) (ρ x).toTree (ρ y).toTree

end DeciENSSE
