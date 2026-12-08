import DeciENSSE.Core.Basic
import DeciENSSE.NSSE.Basic

/-! # Full-signature flat syntax and semantics

The namespace `Core.Full` provides the flat constraint syntax over `{⊥, f, ⊤}` with arbitrary
variable carriers, its semantics over arbitrary, regular, and finite trees (this module), and
the covariant constraint machinery used in the decision procedure: cone observations, deductive
closure and least shapes, finite satisfiability, ranked extensions, ground-bound compilation,
finite pinning, and regular graph equations. `Core.Mixed` builds on `Core.Full` at arbitrary
variance.

The suffix `T` on `LitT`, `HoldsT`, `SatT`, and `ExistsEntailsT` distinguishes the full
signature `{⊥, f, ⊤}` (which includes both `x = ⊥` and `x = ⊤`) from the move-only covariant
rules `Core.Lit`.

## Main declarations

- `LitT`, `LitT.map`, `LitT.vars`, `HoldsT`, `SatT`: full-signature syntax and satisfaction.
- `moveLit`: forget leaf equations to obtain a pushdown rule `Core.Lit`.
- `ExistsEntailsTIn`, `ExistsEntailsT`, `ExistsEntailsTReg`, `ExistsEntailsTFin`: existential
  entailment in a tree class and in the three standard classes.
- `SatisfiableIn`, `SatFin`: satisfiability in a tree class and over finite trees.
- `signedLit`, `signed`: the signed translation into covariant literals on paired signed
  variables.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ}

/-- Flat literals over `{⊥, f, ⊤}`: variable inequalities, constructor bounds, and leaf
equations. -/
inductive LitT (n : ℕ) (V : Type*) where
  /-- Variable inequality `u ≤ v`. -/
  | le (u v : V)
  /-- Constructor lower bound `f(a) ≤ u`. -/
  | fLe (a : Fin n → V) (u : V)
  /-- Constructor upper bound `u ≤ f(a)`. -/
  | leF (u : V) (a : Fin n → V)
  /-- Bottom equation `u = ⊥`. -/
  | eqBot (u : V)
  /-- Top equation `u = ⊤`. -/
  | eqTop (u : V)
  deriving DecidableEq

/-- Rename every variable in a literal. -/
def LitT.map {V W : Type*} (f : V → W) : LitT n V → LitT n W
  | .le u v => .le (f u) (f v)
  | .fLe a u => .fLe (f ∘ a) (f u)
  | .leF u a => .leF (f u) (f ∘ a)
  | .eqBot u => .eqBot (f u)
  | .eqTop u => .eqTop (f u)

/-- List all variables occurring in a literal. -/
def LitT.vars {V : Type*} : LitT n V → List V
  | .le u v => [u, v]
  | .fLe a u | .leF u a => (List.finRange n).map a ++ [u]
  | .eqBot u | .eqTop u => [u]

/-- Extract the pushdown rule (`Core.Lit`) of a literal, discarding `x = ⊥` and `x = ⊤`. -/
def moveLit {V : Type*} : LitT n V → Option (Lit n V)
  | .le u v => some (.le u v)
  | .fLe a u => some (.fLe a u)
  | .leF u a => some (.leF u a)
  | .eqBot _ | .eqTop _ => none

/-- A variable inequality belongs to `Γ.filterMap moveLit` if and only if it belongs to `Γ`. -/
@[simp] theorem le_mem_filterMap_moveLit {V : Type*} {Γ : List (LitT n V)} {x y : V} :
    Lit.le x y ∈ Γ.filterMap moveLit ↔ LitT.le x y ∈ Γ := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨l, hl, h⟩ => by cases l <;> simp_all [moveLit], fun h => ⟨_, h, rfl⟩⟩

/-- A constructor lower bound belongs to `Γ.filterMap moveLit` if and only if it belongs to
`Γ`. -/
@[simp] theorem fLe_mem_filterMap_moveLit {V : Type*} {Γ : List (LitT n V)} {a : Fin n → V}
    {u : V} : Lit.fLe a u ∈ Γ.filterMap moveLit ↔ LitT.fLe a u ∈ Γ := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨l, hl, h⟩ => by cases l <;> simp_all [moveLit], fun h => ⟨_, h, rfl⟩⟩

/-- A constructor upper bound belongs to `Γ.filterMap moveLit` if and only if it belongs to
`Γ`. -/
@[simp] theorem leF_mem_filterMap_moveLit {V : Type*} {Γ : List (LitT n V)} {u : V}
    {a : Fin n → V} : Lit.leF u a ∈ Γ.filterMap moveLit ↔ LitT.leF u a ∈ Γ := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨l, hl, h⟩ => by cases l <;> simp_all [moveLit], fun h => ⟨_, h, rfl⟩⟩

/-- Interpret a full-signature literal under variance `c` and tree assignment `ρ`. -/
def HoldsT {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n) : LitT n V → Prop
  | .le u v => Tree.Le c (ρ u) (ρ v)
  | .fLe a u => Tree.Le c (Tree.node (ρ ∘ a)) (ρ u)
  | .leF u a => Tree.Le c (ρ u) (Tree.node (ρ ∘ a))
  | .eqBot u => ρ u = Tree.bot
  | .eqTop u => ρ u = Tree.top

/-- Renaming a literal is equivalent to precomposing the assignment. -/
@[simp] theorem holdsT_map {V W : Type*} (c : Fin n → Bool)
    (f : V → W) (ρ : W → Tree n) (l : LitT n V) :
    HoldsT c ρ (l.map f) ↔ HoldsT c (ρ ∘ f) l := by
  cases l <;> rfl

/-- Satisfaction of a literal depends only on the values of its occurring variables. -/
theorem holdsT_congr {V : Type*} (c : Fin n → Bool) (l : LitT n V)
    {ρ τ : V → Tree n} (h : ∀ v ∈ l.vars, ρ v = τ v) :
    HoldsT c ρ l ↔ HoldsT c τ l := by
  cases l with
  | le u v =>
    simp only [LitT.vars, List.forall_mem_cons] at h
    simp only [HoldsT, h.1, h.2.1]
  | fLe a u | leF u a =>
    have hu := h u (by simp [LitT.vars])
    have ha : ρ ∘ a = τ ∘ a := funext fun i => h (a i) (by simp [LitT.vars])
    simp only [HoldsT, hu, ha]
  | eqBot u | eqTop u =>
    simp only [LitT.vars, List.forall_mem_cons] at h
    simp only [HoldsT, h.1]

/-- Satisfaction of a conjunction of full-signature literals. -/
def SatT {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n)
    (χ : List (LitT n V)) : Prop :=
  ∀ l ∈ χ, HoldsT c ρ l

/-- Renaming a conjunction precomposes the assignment. -/
@[simp] theorem satT_map {V W : Type*} (c : Fin n → Bool) (f : V → W)
    (ρ : W → Tree n) (χ : List (LitT n V)) :
    SatT c ρ (χ.map (LitT.map f)) ↔ SatT c (ρ ∘ f) χ := by
  simp [SatT]

/-- Satisfaction of an appended conjunction splits into its two conjuncts. -/
@[simp] theorem satT_append {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n)
    (χ ψ : List (LitT n V)) : SatT c ρ (χ ++ ψ) ↔ SatT c ρ χ ∧ SatT c ρ ψ := by
  simp [SatT, or_imp, forall_and]

/-- Satisfaction of a `flatMap` conjunction holds if and only if each generated list holds. -/
@[simp] theorem satT_flatMap {V W : Type*} (c : Fin n → Bool) (ρ : V → Tree n)
    (xs : List W) (f : W → List (LitT n V)) :
    SatT c ρ (xs.flatMap f) ↔ ∀ x ∈ xs, SatT c ρ (f x) := by
  simp only [SatT, List.mem_flatMap]
  exact ⟨fun h x hx l hl => h l ⟨x, hx, hl⟩, fun h l ⟨x, hx, hl⟩ => h x hx l hl⟩

/-- Existence of a solution in tree class `C` under variance `c`. -/
def SatisfiableIn {V : Type*} (C : Tree n → Prop) (c : Fin n → Bool)
    (χ : List (LitT n V)) : Prop :=
  ∃ ρ, (∀ v, C (ρ v)) ∧ SatT c ρ χ

/-- Existence of a finite-tree solution under variance `c`. -/
abbrev SatFin {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V)) : Prop :=
  SatisfiableIn (fun t => ∃ g : FTree n, g.toTree = t) c χ

/-- `SatFin c χ` holds if and only if some assignment of inductive finite trees solves `χ`. -/
theorem satFin_iff_exists {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V)) :
    SatFin c χ ↔ ∃ σ : V → FTree n, SatT c (FTree.toTree ∘ σ) χ := by
  constructor
  · rintro ⟨ρ, hρ, hs⟩
    choose σ hσ using hρ
    exact ⟨σ, (funext hσ : FTree.toTree ∘ σ = ρ) ▸ hs⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, fun v => ⟨σ v, rfl⟩, hσ⟩

/-- Existential entailment `φ ⊨ ∃ Z. ψ` restricted to tree class `C`: every visible solution in
`C` extends to a hidden solution in `C`. -/
def ExistsEntailsTIn {X Z : Type*} (C : Tree n → Prop) (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ ρ, (∀ x, C (ρ x)) → SatT c ρ φ →
    ∃ σ, (∀ z, C (σ z)) ∧ SatT c (Sum.elim ρ σ) ψ

/-- Existential entailment `φ ⊨ ∃ Z. ψ` over arbitrary trees. -/
def ExistsEntailsT {X Z : Type*} (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ExistsEntailsTIn (fun _ => True) c φ ψ

/-- Existential entailment `φ ⊨ ∃ Z. ψ` over regular trees (presented by `RGraph n`). -/
def ExistsEntailsTReg {X Z : Type*} (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ ρ : X → RGraph n, SatT c (RGraph.unfold ∘ ρ) φ →
    ∃ σ : Z → RGraph n,
      SatT c (Sum.elim (RGraph.unfold ∘ ρ) (RGraph.unfold ∘ σ)) ψ

/-- Existential entailment `φ ⊨ ∃ Z. ψ` over finite trees (presented by `FTree n`). -/
def ExistsEntailsTFin {X Z : Type*} (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ ρ : X → FTree n, SatT c (FTree.toTree ∘ ρ) φ →
    ∃ σ : Z → FTree n,
      SatT c (Sum.elim (FTree.toTree ∘ ρ) (FTree.toTree ∘ σ)) ψ

/-! ## Signed translation

Each variable `v` splits into a positive copy `(v, false)` and a negative copy `(v, true)`.
Contravariant children flip the sign copy, and the negative clause reverses inequalities and
exchanges `⊥` and `⊤`. `Core.Mixed.signedSys` projects out the move rules for the leaf automata,
and `Core.Mixed.SignSelection` uses the full signed translation for satisfiability with
variance. -/

section Signed

variable {V : Type*}

/-- Translate a single literal into its positive and negative covariant copies. -/
def signedLit (c : Fin n → Bool) : LitT n V → List (LitT n (V × Bool))
  | .le u v => [.le (u, false) (v, false), .le (v, true) (u, true)]
  | .fLe a u => [.fLe (fun i => (a i, c i)) (u, false),
      .leF (u, true) (fun i => (a i, !(c i)))]
  | .leF u a => [.leF (u, false) (fun i => (a i, c i)),
      .fLe (fun i => (a i, !(c i))) (u, true)]
  | .eqBot u => [.eqBot (u, false), .eqTop (u, true)]
  | .eqTop u => [.eqTop (u, false), .eqBot (u, true)]

/-- Translate a system into a covariant system on signed variables `V × Bool`. -/
def signed (c : Fin n → Bool) (χ : List (LitT n V)) : List (LitT n (V × Bool)) :=
  χ.flatMap (signedLit c)

end Signed

end DeciENSSE.Core.Full
