import Mathlib.Logic.Equiv.Fin.Basic
import DeciENSSE.Core.Main
import DeciENSSE.Semantics
import DeciENSSE.TopFree

/-! # Decidable existential subtype entailment

Existential non-structural subtype entailment `φ ⊨ ∃ z̄. ψ` is decidable for a single constructor
`f` of arbitrary arity `n ≥ 0` over arbitrary, regular, and finite trees, in both signatures:

- Over `{⊥, f, ⊤}` with arbitrary variance `c : Fin n → Bool`: `decideExistsEntails`,
  `decideExistsEntailsReg`, and `decideExistsEntailsFin`.
- Over `{⊥, f}` with covariant `f` and top-free trees: `decideExistsEntailsTopFree`,
  `decideExistsEntailsTopFreeReg`, and `decideExistsEntailsTopFreeFin`.

All six deciders are computable definitions backed by finite searches rather than `noncomputable`
classical choices; each `_correct` theorem is an instance of `decide_eq_true_iff`.

## Architecture

Each decider translates public flat constraints into the core syntax and calls `DeciENSSE.Core.Main`
(which handles arity `0` via root-label enumeration in `DeciENSSE.Core.Nullary` and positive
arities via `DeciENSSE.Core.Mixed`):

- **Full signature (`{⊥, f, ⊤}`):** `toCoreFull` and `splitFull` translate constraints to carriers
  `Fin k` and `Fin k ⊕ Fin h`. For arbitrary trees, `Core.Mixed.decideExistsEntails`
  (`DeciENSSE.Core.Mixed.Extract.Decide`) tests satisfiability of both systems, checks (I0) up to
  `Core.Mixed.condI0Bound` (`DeciENSSE.Core.Mixed.Summaries.CondI0`), checks (U) up to
  `Core.Mixed.unitBound` (`DeciENSSE.Core.Mixed.Unit.UnitBound`), and searches extracted two-word
  instances for holes up to `2 ^ Core.Mixed.extractedHoleExponent`
  (`DeciENSSE.Core.Mixed.Extract.HoleBound`, combining `DeciENSSE.Core.Words.Bound` for non-mortal
  holes and `DeciENSSE.Core.Words.Marked` / `DeciENSSE.Tuple` for mortal holes). Regular-tree
  entailment coincides with arbitrary-tree entailment
  (`Core.Mixed.existsEntailsTReg_iff_existsEntailsT`), and finite-tree entailment reduces to finite
  satisfiability and arbitrary-tree entailment (`Core.Mixed.existsEntailsTFin_iff_not_satFin_or`).
- **Top-free signature (`{⊥, f}`):** `toCoreTopFree` and `splitTopFree` embed `{⊥, f}` literals and
  attach visible and hidden guards (`DeciENSSE.TopFree`), reducing covariant top-free entailment in
  every class with `TopFree.HasGuards` to the full signature at covariant variance.

## Main declarations

- `decideExistsEntails`, `decideExistsEntailsReg`, `decideExistsEntailsFin`, and `_correct`:
  full-signature deciders.
- `decideExistsEntailsTopFree`, `decideExistsEntailsTopFreeReg`, `decideExistsEntailsTopFreeFin`,
  and `_correct`: top-free covariant deciders.
- `toCoreFull`, `splitFull`, `existsEntails_iff_core`, `existsEntailsReg_iff_core`,
  `existsEntailsFin_iff_core`: full-signature translation to core syntax.
- `toCoreTopFree`, `splitTopFree`, `existsEntailsTopFree_iff_core`,
  `existsEntailsTopFreeReg_iff_core`, `existsEntailsTopFreeFin_iff_core`: guarded top-free
  translation to core syntax.
- `existsEntailsTopFreeReg_iff`: equivalence of regular and arbitrary top-free entailment.
-/

namespace DeciENSSE

/-! ## Translation of the full signature `{⊥, f, ⊤}` -/

/-- Convert a full-signature public literal to core syntax. -/
def toCoreFull {n k : ℕ} : ELit n k → Core.Full.LitT n (Fin k)
  | .le x y => .le x y
  | .leF x a => .leF x a
  | .fLe a x => .fLe a x
  | .eqBot x => .eqBot x
  | .eqTop x => .eqTop x

/-- Split visible and hidden indices of a consequent into `Fin k ⊕ Fin h`. -/
def splitFull {n k h : ℕ} (ψ : EConstraint n (k + h)) :
    List (Core.Full.LitT n (Fin k ⊕ Fin h)) :=
  ψ.map fun l => (toCoreFull l).map finSumFinEquiv.symm

/-- Literal conversion preserves satisfaction. -/
@[simp] theorem holds_toCoreFull {n k : ℕ} (c : Fin n → Bool)
    (ρ : V k → Tree n) (l : ELit n k) :
    Core.Full.HoldsT c ρ (toCoreFull l) ↔ l.holds c ρ := by
  cases l <;> rfl

/-- Conjunction conversion preserves satisfaction. -/
@[simp] theorem sat_toCoreFull {n k : ℕ} (c : Fin n → Bool)
    (ρ : V k → Tree n) (φ : EConstraint n k) :
    Core.Full.SatT c ρ (φ.map toCoreFull) ↔ ESat c ρ φ := by
  simp [Core.Full.SatT, ESat]

/-- `Sum.elim ρ σ ∘ finSumFinEquiv.symm` coincides with `join ρ σ`. -/
theorem sumElim_comp_finSumFinEquiv {k h : ℕ} {A : Type*}
    (ρ : V k → A) (σ : V h → A) :
    Sum.elim ρ σ ∘ finSumFinEquiv.symm = join ρ σ := by
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [join]

/-- Splitting consequent indices preserves satisfaction under combined assignments. -/
@[simp] theorem sat_splitFull {n k h : ℕ} (c : Fin n → Bool)
    (ρ : V k → Tree n) (σ : V h → Tree n) (ψ : EConstraint n (k + h)) :
    Core.Full.SatT c (Sum.elim ρ σ) (splitFull ψ) ↔ ESat c (join ρ σ) ψ := by
  simp [Core.Full.SatT, splitFull, sumElim_comp_finSumFinEquiv, ESat]

/-- Public and core full-signature entailment coincide over arbitrary trees. -/
theorem existsEntails_iff_core {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    ExistsEntails c φ ψ ↔
      Core.Full.ExistsEntailsT c (φ.map toCoreFull) (splitFull ψ) := by
  simp [ExistsEntails, Core.Full.ExistsEntailsT, Core.Full.ExistsEntailsTIn]

/-- Public and core full-signature entailment coincide over regular trees. -/
theorem existsEntailsReg_iff_core {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    ExistsEntailsReg c φ ψ ↔
      Core.Full.ExistsEntailsTReg c (φ.map toCoreFull) (splitFull ψ) := by
  simp [ExistsEntailsReg, Core.Full.ExistsEntailsTReg]

/-- Public and core full-signature entailment coincide over finite trees. -/
theorem existsEntailsFin_iff_core {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    ExistsEntailsFin c φ ψ ↔
      Core.Full.ExistsEntailsTFin c (φ.map toCoreFull) (splitFull ψ) := by
  simp [ExistsEntailsFin, Core.Full.ExistsEntailsTFin]

/-! ## Translation of the top-free signature `{⊥, f}`

Each `{⊥, f}` literal embeds into `ELit` via `BFLit.toELit`, and covariant satisfaction agrees with
full-signature satisfaction at variance `fun _ => false`. The top-freeness gadget of
`DeciENSSE.TopFree` attaches a visible guard `g ≤ f(g, …, g)` above every visible variable and a
hidden guard above every hidden variable, expanding the carriers to `Option (Fin k)` and
`Option (Fin h)` with `none` as the guard. -/

/-- Translate a `{⊥, f}` antecedent to core syntax with a visible guard. -/
def toCoreTopFree {n k : ℕ} (φ : BFConstraint n k) :
    List (Core.Full.LitT n (Option (Fin k))) :=
  TopFree.gadgetAnte (List.finRange k) ((φ.map BFLit.toELit).map toCoreFull)

/-- Translate a `{⊥, f}` consequent to core syntax with split indices and a hidden guard. -/
def splitTopFree {n k h : ℕ} (ψ : BFConstraint n (k + h)) :
    List (Core.Full.LitT n (Option (Fin k) ⊕ Option (Fin h))) :=
  TopFree.gadgetCons (List.finRange h) (splitFull (ψ.map BFLit.toELit))

/-- Top-free entailment reduces to guarded full-signature entailment over arbitrary trees. -/
theorem existsEntailsTopFree_iff_core {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    ExistsEntailsTopFree φ ψ ↔
      Core.Full.ExistsEntailsT (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ) := by
  rw [toCoreTopFree, splitTopFree,
    ← TopFree.existsEntailsT_iff_gadget List.mem_finRange List.mem_finRange]
  simp only [ExistsEntailsTopFree, Core.Full.ExistsEntailsTIn, BFSat, sat_toCoreFull,
    sat_splitFull]

/-- Top-free entailment reduces to guarded full-signature entailment over regular trees. -/
theorem existsEntailsTopFreeReg_iff_core {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    ExistsEntailsTopFreeReg φ ψ ↔
      Core.Full.ExistsEntailsTReg (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ) := by
  rw [toCoreTopFree, splitTopFree,
    ← TopFree.existsEntailsTReg_iff_gadget List.mem_finRange List.mem_finRange,
    Core.Full.existsEntailsTIn_presentation_iff]
  simp only [ExistsEntailsTopFreeReg, BFSat, sat_toCoreFull, sat_splitFull]

/-- Top-free entailment reduces to guarded full-signature entailment over finite trees. -/
theorem existsEntailsTopFreeFin_iff_core {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    ExistsEntailsTopFreeFin φ ψ ↔
      Core.Full.ExistsEntailsTFin (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ) := by
  rw [toCoreTopFree, splitTopFree,
    ← TopFree.existsEntailsTFin_iff_gadget List.mem_finRange List.mem_finRange,
    Core.Full.existsEntailsTIn_presentation_iff]
  simp only [ExistsEntailsTopFreeFin, BFSat, sat_toCoreFull, sat_splitFull]

/-- Over `{⊥, f}`, regular and arbitrary top-free existential entailment coincide. -/
theorem existsEntailsTopFreeReg_iff {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    ExistsEntailsTopFreeReg φ ψ ↔ ExistsEntailsTopFree φ ψ := by
  rw [existsEntailsTopFreeReg_iff_core, existsEntailsTopFree_iff_core]
  exact Core.Mixed.existsEntailsTReg_iff_existsEntailsT _ _ _

/-! ## Deciders for `{⊥, f, ⊤}` -/

/-- Decide full-signature existential entailment over arbitrary trees. -/
@[instance_reducible] def decideExistsEntails {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Decidable (ExistsEntails c φ ψ) :=
  letI := Core.Main.decideExistsEntails c (φ.map toCoreFull) (splitFull ψ)
  decidable_of_iff _ (existsEntails_iff_core c φ ψ).symm

/-- `decideExistsEntails` returns `true` if and only if arbitrary-tree entailment holds. -/
theorem decideExistsEntails_correct {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    @decide _ (decideExistsEntails c φ ψ) = true ↔ ExistsEntails c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntails c φ ψ)

/-- Decide full-signature existential entailment over regular trees. -/
@[instance_reducible] def decideExistsEntailsReg {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Decidable (ExistsEntailsReg c φ ψ) :=
  letI := Core.Main.decideExistsEntailsReg c (φ.map toCoreFull) (splitFull ψ)
  decidable_of_iff _ (existsEntailsReg_iff_core c φ ψ).symm

/-- `decideExistsEntailsReg` returns `true` if and only if regular-tree entailment holds. -/
theorem decideExistsEntailsReg_correct {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    @decide _ (decideExistsEntailsReg c φ ψ) = true ↔ ExistsEntailsReg c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsReg c φ ψ)

/-- Decide full-signature existential entailment over finite trees. -/
@[instance_reducible] def decideExistsEntailsFin {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Decidable (ExistsEntailsFin c φ ψ) :=
  letI := Core.Main.decideExistsEntailsFin c (φ.map toCoreFull) (splitFull ψ)
  decidable_of_iff _ (existsEntailsFin_iff_core c φ ψ).symm

/-- `decideExistsEntailsFin` returns `true` if and only if finite-tree entailment holds. -/
theorem decideExistsEntailsFin_correct {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    @decide _ (decideExistsEntailsFin c φ ψ) = true ↔ ExistsEntailsFin c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsFin c φ ψ)

/-! ## Deciders for `{⊥, f}` -/

/-- Decide top-free covariant existential entailment over arbitrary trees. -/
@[instance_reducible] def decideExistsEntailsTopFree {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Decidable (ExistsEntailsTopFree φ ψ) :=
  letI := Core.Main.decideExistsEntails (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ)
  decidable_of_iff _ (existsEntailsTopFree_iff_core φ ψ).symm

/-- `decideExistsEntailsTopFree` returns `true` if and only if top-free arbitrary-tree entailment
holds. -/
theorem decideExistsEntailsTopFree_correct {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    @decide _ (decideExistsEntailsTopFree φ ψ) = true ↔ ExistsEntailsTopFree φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTopFree φ ψ)

/-- Decide top-free covariant existential entailment over regular trees. -/
@[instance_reducible] def decideExistsEntailsTopFreeReg {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Decidable (ExistsEntailsTopFreeReg φ ψ) :=
  letI := Core.Main.decideExistsEntailsReg (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ)
  decidable_of_iff _ (existsEntailsTopFreeReg_iff_core φ ψ).symm

/-- `decideExistsEntailsTopFreeReg` returns `true` if and only if top-free regular-tree entailment
holds. -/
theorem decideExistsEntailsTopFreeReg_correct {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    @decide _ (decideExistsEntailsTopFreeReg φ ψ) = true ↔ ExistsEntailsTopFreeReg φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTopFreeReg φ ψ)

/-- Decide top-free covariant existential entailment over finite trees. -/
@[instance_reducible] def decideExistsEntailsTopFreeFin {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) : Decidable (ExistsEntailsTopFreeFin φ ψ) :=
  letI := Core.Main.decideExistsEntailsFin (fun _ => false) (toCoreTopFree φ) (splitTopFree ψ)
  decidable_of_iff _ (existsEntailsTopFreeFin_iff_core φ ψ).symm

/-- `decideExistsEntailsTopFreeFin` returns `true` if and only if top-free finite-tree entailment
holds. -/
theorem decideExistsEntailsTopFreeFin_correct {n k h : ℕ} (φ : BFConstraint n k)
    (ψ : BFConstraint n (k + h)) :
    @decide _ (decideExistsEntailsTopFreeFin φ ψ) = true ↔ ExistsEntailsTopFreeFin φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTopFreeFin φ ψ)

end DeciENSSE
