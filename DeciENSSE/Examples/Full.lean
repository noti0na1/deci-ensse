import Mathlib.Tactic.FinCases
import DeciENSSE.Core.Full.AC
import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Full.ACPins
import DeciENSSE.Core.Full.Pinning
import DeciENSSE.Core.Full.TopGraphs
import DeciENSSE.Core.Mixed.Classes.Regular

/-! # Full-signature examples

Concrete trees, observations, ground bounds, and pins exercising the covariant layer `Core.Full`
at unary and ternary arity.

## Main declarations

- `AC.ACExamples`: top and non-bottom cones of a ternary tree.
- `ObservationExamples`, `ACPinsExamples`: observations and their ground bounds.
- `TopExamples`, `GroundExamples`, `PinningExamples`: tree classes, compiled ground bounds, and
  finite bound pinning.
- `TopGraphs.GraphExamples`: regular graph unfoldings and `regularize`.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ}

namespace AC.ACExamples

/-- The third child is observed directly without binary path encoding. -/
theorem ternary_third_child :
    topCone (Tree.node ![Tree.bot, Tree.bot, Tree.top]) [2] ∧
      [2] ∈ nonBotCone (Tree.node ![Tree.bot, Tree.bot, Tree.top]) := by
  constructor
  · simp [topCone, Safety.hasLabel_node_cons _ _ _ Sym.top (by decide)]
  · simp

end AC.ACExamples

namespace ObservationExamples

/-- At child `2`, the tree is `⊤`: the path lies in both the non-bottom cone and the top cone, so
it lies outside the non-bottom cone of the dual. -/
theorem ternary_flags :
    let ρ : Unit → Tree 3 := fun _ => Tree.node ![Tree.bot, Tree.bot, Tree.top]
    (⟨false, (), [2], true⟩ : Observation 3 Unit).Holds ρ ∧
      (⟨true, (), [2], false⟩ : Observation 3 Unit).Holds ρ := by
  simp [Observation.Holds]

/-- Lower and upper ground bounds jointly pin any finite tree. -/
theorem ground_bounds_nonvacuous (g : FTree n) :
    (⟨(), true, g⟩ : GroundBound n Unit).Holds (fun _ => false) (fun _ => g.toTree) ∧
      (⟨(), false, g⟩ : GroundBound n Unit).Holds (fun _ => false) (fun _ => g.toTree) :=
  ⟨treeLe_refl _ _, treeLe_refl _ _⟩

end ObservationExamples

namespace TopExamples

/-- `⊤` is finite. -/
theorem finite_top : IsFinite (Tree.top : Tree n) := ⟨FTree.top, rfl⟩

/-- `⊤` is regular. -/
theorem regular_top : Full.IsRegular (Tree.top : Tree n) := by
  apply (Characterization.unfold_range_iff _).mpr
  exact Characterization.subtrees_finite_of_domain_finite _
    (Characterization.domain_toTree_finite FTree.top)

/-- A satisfiable ternary system satisfies `FiniteBoundPinning`. -/
theorem finite_pinning_nonvacuous :
    SatisfiableIn IsFinite (fun _ => false) ([.eqTop ()] : List (LitT 3 Unit)) ∧
      FiniteBoundPinning ([.eqTop ()] : List (LitT 3 Unit)) := by
  constructor
  · exact ⟨fun _ => Tree.top, fun _ => finite_top, by simp [SatT, HoldsT]⟩
  · rintro _ B ⟨ρ, hs, hb⟩
    refine ⟨ρ, ?_, hs, hb⟩
    intro v
    cases v
    have ht : ρ () = Tree.top := hs (.eqTop ()) (by simp)
    rw [ht]
    exact finite_top

end TopExamples

namespace ACPinsExamples

/-- Selecting child `2` fills both siblings with `⊥`. -/
theorem ternary_lower : ACPins.lower [2] (.top : FTree 3) = .node ![.bot, .bot, .top] := by
  simp only [ACPins.lower]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- At arity `1`, `ACPins.lower` requires no sibling fillers. -/
theorem unary_lower : ACPins.lower [0] (.top : FTree 1) = .node (fun _ => .top) := by
  simp only [ACPins.lower]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Both positive observations of a `⊤` third child yield valid ground bounds. -/
theorem ternary_bounds :
    let ρ : Unit → Tree 3 := fun _ => Tree.node ![Tree.bot, Tree.bot, Tree.top]
    (⟨false, (), [2], true⟩ : Observation 3 Unit).bound.Holds (fun _ => false) ρ ∧
      (⟨true, (), [2], false⟩ : Observation 3 Unit).bound.Holds (fun _ => false) ρ := by
  simp only [observation_bound]
  exact ObservationExamples.ternary_flags

end ACPinsExamples

namespace GroundExamples

/-- A lower ground bound compiles to one constructor literal plus extreme equations for `⊤` leaves
(`⊥` leaves need none). -/
theorem ternary_lower_compile :
    GroundCompiler.compile true (0 : ℕ) (.node ![.bot, .bot, .top] : FTree 3)
      (fun o => o.1.val + 1) = [.fLe (fun i => i.val + 1) 0, .eqTop 3] := by
  simp [GroundCompiler.compile, List.finRange_succ]

/-- An upper ground bound compiles in the reverse direction, so `⊥` leaves emit equations. -/
theorem ternary_upper_compile :
    GroundCompiler.compile false (0 : ℕ) (.node ![.bot, .bot, .top] : FTree 3)
      (fun o => o.1.val + 1) = [.leF 0 (fun i => i.val + 1), .eqBot 1, .eqBot 2] := by
  simp [GroundCompiler.compile, List.finRange_succ]

/-- A ternary system and a ground bound jointly realized by a finite solution. -/
theorem ternary_realized :
    ∃ σ : Fin 2 → FTree 3, Covariant.Sat (FTree.toTree ∘ σ) [.eqTop 1] ∧
      ∀ b ∈ [(⟨0, true, .node ![.bot, .bot, .top]⟩ : GroundBound 3 (Fin 2))],
        b.Holds (fun _ => false) (FTree.toTree ∘ σ) := by
  refine Pinning.realize_bounds _ _ ⟨![.node ![.bot, .bot, .top], .top], ?_⟩
    ⟨FTree.toTree ∘ ![.node ![.bot, .bot, .top], .top], ?_, ?_⟩
  · simp [Covariant.Sat, Covariant.Holds]
  · simp [Covariant.Sat, Covariant.Holds]
  · simp [GroundBound.Holds]

end GroundExamples

namespace PinningExamples

/-- A nonempty system over an infinite variable type `ℕ`, including a copy literal. -/
def sample (n : ℕ) : List (LitT n ℕ) :=
  [.eqBot 0, .le 0 1, .fLe (fun _ => 0) 1]

/-- Finite assignment witnessing `sample n` and its ground bounds. -/
def assignment (g : FTree n) : ℕ → Tree n :=
  fun v => if v = 1 then g.toTree else Tree.bot

/-- Every value of `assignment g` is finite. -/
theorem assignment_finite (g : FTree n) (v : ℕ) : IsFinite (assignment g v) := by
  by_cases hv : v = 1
  · exact ⟨g, by simp [assignment, hv]⟩
  · exact ⟨.bot, by simp [assignment, hv]⟩

/-- `assignment (.node a)` satisfies `sample n`. -/
theorem assignment_sat (a : Fin n → FTree n) :
    SatT (fun _ => false) (assignment (.node a)) (sample n) := by
  simp [sample, SatT, HoldsT, assignment, Tree.node_le_node_iff]

/-- `sample n` is finitely satisfiable. -/
theorem sample_finite (n : ℕ) : SatisfiableIn IsFinite (fun _ => false) (sample n) :=
  ⟨assignment (.node (fun _ => .bot)), assignment_finite _, assignment_sat _⟩

/-- Opposite ground bounds pinning `v = 1` to the finite tree with `⊤` at child `i`. -/
def bounds (i : Fin n) : List (GroundBound n ℕ) :=
  [⟨1, true, ACPins.lower [i] .top⟩, ⟨1, false, ACPins.lower [i] .top⟩]

/-- `sample n` and `bounds i` admit a common solution. -/
theorem sample_joint (i : Fin n) :
    ∃ ρ, SatT (fun _ => false) ρ (sample n) ∧ ∀ b ∈ bounds i, b.Holds (fun _ => false) ρ := by
  refine ⟨assignment (ACPins.lower [i] .top), assignment_sat _, ?_⟩
  simp [bounds, GroundBound.Holds, assignment]

/-- `finiteBoundPinning` realizes `sample n` and `bounds i` finitely over the infinite carrier `ℕ`.
-/
theorem sample_realized (i : Fin n) :
    ∃ τ, (∀ v, IsFinite (τ v)) ∧ SatT (fun _ => false) τ (sample n) ∧
      ∀ b ∈ bounds i, b.Holds (fun _ => false) τ :=
  finiteBoundPinning (sample n) (sample_finite n) (bounds i) (sample_joint i)

end PinningExamples

namespace TopGraphs.GraphExamples

/-- A ternary regular graph whose third child differs from the first two. -/
def ternaryGraph : RGraph 3 where
  size := 3
  root := 0
  label := ![.f, .bot, .top]
  child := fun _ => ![1, 1, 2]

/-- Every model of the graph equations labels child `2` with `⊤`. -/
theorem ternary_third_child {τ : States (fun _ : Unit => ternaryGraph) → Tree 3}
    (h : Model (fun _ : Unit => ternaryGraph) τ) :
    (τ ⟨(), ternaryGraph.root⟩).fn [2] = some Sym.top := by
  rw [model_unique _ h]
  rfl

/-- Simultaneous lower and upper graph bounds pin a regular solution to `ternaryGraph.unfold`. -/
theorem ternary_regularize :
    ∃ τ : Unit → Tree 3, (∀ v, ∃ g : RGraph 3, g.unfold = τ v) ∧
      τ () = ternaryGraph.unfold := by
  obtain ⟨τ, hc, _, hb⟩ := Core.Mixed.regularize (fun _ => false) ([] : List (LitT 3 Unit))
    (fun _ : Unit => ternaryGraph) [⟨(), (), true⟩, ⟨(), (), false⟩]
    ⟨fun _ => ternaryGraph.unfold, by simp [SatT], by simp [GraphBound.Holds, treeLe_refl]⟩
  exact ⟨τ, hc, treeLe_antisymm (hb ⟨(), (), false⟩ (by simp))
    (hb ⟨(), (), true⟩ (by simp))⟩

end TopGraphs.GraphExamples

end DeciENSSE.Core.Full
