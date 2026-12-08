import DeciENSSE.Core.Full.AC
import DeciENSSE.Core.Full.Basic
import DeciENSSE.Trees.Characterization

/-! # Observations, ground bounds, and regular and finite trees

An `Observation` asserts or denies membership of a path in the non-bottom cone of a variable
or of its dual (the complement of its top cone; see `DeciENSSE.Core.Full.AC`). A `GroundBound`
compares a variable with a finite tree under a variance order.

Regular trees (`IsRegular`) and finite trees (`IsFinite`) are preserved by variance
normalization and leaf duality. Ground-bound pinning (`FiniteBoundPinning`) states that any
finite list of ground bounds satisfied in some covariant solution of a system is also satisfied
in a finite covariant solution, provided the system is finitely satisfiable.

## Main declarations

- `Observation`, `Observation.Holds`: path observations on tree assignments.
- `GroundBound`, `GroundBound.Holds`, `GroundBound.map`: lower and upper bounds by finite trees.
- `IsRegular`, `IsFinite`: regular and finite tree predicates.
- `isFinite_normalize_iff`, `isRegular_normalize_iff`, `isFinite_dual_iff`: preservation under
  normalization and duality.
- `FiniteBoundPinning`: finite realization of ground bounds.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ}

/-- A single-path observation on a variable: membership in `AC.nonBotCone` of the variable's
value (`dual = false`) or of its dual (`dual = true`), either asserted (`value = true`) or
denied (`value = false`). -/
structure Observation (n : ℕ) (X : Type*) where
  /-- Whether to observe the dual tree (i.e., the complement of `AC.topCone`). -/
  dual : Bool
  /-- The observed variable. -/
  var : X
  /-- The observed path. -/
  word : List (Fin n)
  /-- Whether membership is asserted (`true`) or denied (`false`). -/
  value : Bool

/-- Interpret an observation under a tree assignment. -/
def Observation.Holds {X : Type*} (ρ : X → Tree n) (o : Observation n X) : Prop :=
  let t := if o.dual then Tree.dual (ρ o.var) else ρ o.var
  if o.value then o.word ∈ AC.nonBotCone t else o.word ∉ AC.nonBotCone t

/-- A finite lower or upper bound comparing a variable with an inductive finite tree. -/
structure GroundBound (n : ℕ) (V : Type*) where
  /-- The bounded variable. -/
  var : V
  /-- Whether `tree` is a lower bound (`true`) or an upper bound (`false`). -/
  lower : Bool
  /-- The bounding finite tree. -/
  tree : FTree n

/-- Interpret a ground bound under variance `c` and tree assignment `ρ`. -/
def GroundBound.Holds {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n)
    (b : GroundBound n V) : Prop :=
  if b.lower then Tree.Le c b.tree.toTree (ρ b.var)
  else Tree.Le c (ρ b.var) b.tree.toTree

/-- Rename the bounded variable of a ground bound. -/
def GroundBound.map {V W : Type*} (f : V → W) (b : GroundBound n V) : GroundBound n W :=
  ⟨f b.var, b.lower, b.tree⟩

/-- A renamed ground bound holds under `ρ` if and only if the original holds under `ρ ∘ f`. -/
@[simp] theorem GroundBound.holds_map {V W : Type*} (c : Fin n → Bool) (f : V → W)
    (b : GroundBound n V) (ρ : W → Tree n) :
    (b.map f).Holds c ρ ↔ b.Holds c (ρ ∘ f) := Iff.rfl

/-! ## Regular and finite trees -/

/-- A tree is regular when it is the unfolding of some finite rooted graph. -/
def IsRegular (t : Tree n) : Prop := ∃ g : RGraph n, g.unfold = t

/-- A tree is finite when it is the embedding of some inductive finite tree. -/
def IsFinite (t : Tree n) : Prop := ∃ g : FTree n, g.toTree = t

/-- Normalization preserves and reflects finiteness. -/
theorem isFinite_normalize_iff (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    IsFinite (Tree.normalize c p t) ↔ IsFinite t := by
  simp only [IsFinite, Characterization.toTree_range_iff,
    Characterization.finite_domain_normalize_iff]

/-- Normalization preserves and reflects regularity. -/
theorem isRegular_normalize_iff (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    IsRegular (Tree.normalize c p t) ↔ IsRegular t := by
  simp only [IsRegular, Characterization.unfold_range_iff,
    Characterization.finite_subtrees_normalize_iff]

/-- Leaf duality preserves and reflects finiteness. -/
theorem isFinite_dual_iff (t : Tree n) :
    IsFinite (Tree.dual t) ↔ IsFinite t :=
  isFinite_normalize_iff _ _ t

/-- Ground-bound pinning for a covariant system `χ`: whenever `χ` has a finite covariant solution,
every finite list of ground bounds satisfied in some covariant solution of `χ` is also satisfied
in a finite covariant solution of `χ`. -/
def FiniteBoundPinning {V : Type*} (χ : List (LitT n V)) : Prop :=
  SatisfiableIn IsFinite (fun _ => false) χ →
    ∀ B : List (GroundBound n V),
      (∃ ρ, SatT (fun _ => false) ρ χ ∧ ∀ b ∈ B, b.Holds (fun _ => false) ρ) →
      ∃ τ, (∀ v, IsFinite (τ v)) ∧ SatT (fun _ => false) τ χ ∧
        ∀ b ∈ B, b.Holds (fun _ => false) τ

end DeciENSSE.Core.Full
