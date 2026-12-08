import Mathlib.Data.Fintype.Sigma
import DeciENSSE.Core.Full.Observations

/-! # Graph equations for regular trees

A family of finite rooted graphs `g : I → RGraph n` defines a flat system of state equations
(`equations g`) whose unique solution is the family of graph unfoldings (`values g`,
`model_unique`). Appending these equations together with inequalities against graph roots
(`GraphBound.toLit`) lets any regular-model construction preserve finitely many comparisons with
regular trees (see `Core.Mixed.regularize` in `DeciENSSE.Core.Mixed.Classes.Regular`).

## Main declarations

- `States`, `Model`, `values`, `values_model`, `model_unique`: state equations of a family of
  graphs and uniqueness of their unfolding solution.
- `equationsAt`, `equations`, `sat_equations`: flat-literal encoding of the state equations.
- `GraphBound`, `GraphBound.Holds`, `GraphBound.toLit`, `GraphBound.holds_toLit`: inequalities
  comparing variables with graph unfoldings.
-/

namespace DeciENSSE.Core.Full.TopGraphs

variable {n : ℕ} {I V : Type*}

/-- Disjoint union of the state sets of a family of finite graphs. -/
abbrev States (g : I → RGraph n) := Σ i, Fin (g i).size

/-- Right-hand side prescribed by state `q` of graph `g i`. -/
def rhs (g : I → RGraph n) (τ : States g → Tree n) (i : I) (q : Fin (g i).size) : Tree n :=
  match (g i).label q with
  | .bot => Tree.bot
  | .top => Tree.top
  | .f => Tree.node (fun j => τ ⟨i, (g i).child q j⟩)

/-- An assignment solving the state equation at every state of every graph in `g`. -/
def Model (g : I → RGraph n) (τ : States g → Tree n) : Prop :=
  ∀ i q, τ ⟨i, q⟩ = rhs g τ i q

/-- Unfolding of each graph from the designated state. -/
def values (g : I → RGraph n) (q : States g) : Tree n :=
  ((g q.1).reroot q.2).unfold

/-- The graph unfoldings solve the state equations. -/
theorem values_model (g : I → RGraph n) : Model g (values g) := by
  intro i q
  cases hl : (g i).label q with
  | bot => simpa only [rhs, hl, values] using RGraph.unfold_bot ((g i).reroot q) hl
  | top => simpa only [rhs, hl, values] using RGraph.unfold_top ((g i).reroot q) hl
  | f =>
    change ((g i).reroot q).unfold = _
    rw [RGraph.unfold_node _ hl]
    simp only [rhs, hl]
    congr 1

/-- Every solution of the graph state equations equals the unfolding assignment `values g`. -/
theorem model_unique (g : I → RGraph n) {τ : States g → Tree n}
    (h : Model g τ) : τ = values g := by
  have hw : ∀ w : List (Fin n), ∀ i q, (τ ⟨i, q⟩).fn w = (values g ⟨i, q⟩).fn w := by
    intro w
    induction w with
    | nil =>
      intro i q
      rw [h i q, values_model g i q]
      cases hl : (g i).label q <;> simp [rhs, hl]
    | cons j w ih =>
      intro i q
      rw [h i q, values_model g i q]
      cases hl : (g i).label q with
      | bot | top => simp [rhs, hl]
      | f => simpa only [rhs, hl, Tree.node_fn_cons] using ih i ((g i).child q j)
  funext q
  ext1 w
  exact hw w q.1 q.2

/-- Flat literals expressing the state equation at one graph state `q`. -/
def equationsAt (g : I → RGraph n) (q : States g) : List (LitT n (States g)) :=
  match (g q.1).label q.2 with
  | .bot => [.eqBot q]
  | .top => [.eqTop q]
  | .f => [.fLe (fun j => ⟨q.1, (g q.1).child q.2 j⟩) q,
      .leF q (fun j => ⟨q.1, (g q.1).child q.2 j⟩)]

/-- Satisfaction of the literals at state `q` is equivalent to the state equation at `q`. -/
theorem sat_equationsAt (c : Fin n → Bool) (g : I → RGraph n)
    (τ : States g → Tree n) (q : States g) :
    SatT c τ (equationsAt g q) ↔ τ q = rhs g τ q.1 q.2 := by
  cases hl : (g q.1).label q.2 with
  | bot => simp [equationsAt, hl, SatT, HoldsT, rhs]
  | top => simp [equationsAt, hl, SatT, HoldsT, rhs]
  | f =>
    simp only [equationsAt, hl, SatT, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, HoldsT, rhs]
    exact ⟨fun h => treeLe_antisymm h.2 h.1, fun h => h ▸ ⟨treeLe_refl _ _, treeLe_refl _ _⟩⟩

/-- Flat literals collecting the state equations of every state of every graph in `g`. -/
noncomputable def equations [Fintype I] (g : I → RGraph n) : List (LitT n (States g)) :=
  Finset.univ.toList.flatMap (equationsAt g)

/-- Satisfying `equations g` is equivalent to solving `Model g`. -/
theorem sat_equations [Fintype I] (c : Fin n → Bool) (g : I → RGraph n)
    (τ : States g → Tree n) :
    SatT c τ (equations g) ↔ Model g τ := by
  simp only [equations, satT_flatMap, Finset.mem_toList, Finset.mem_univ, forall_const,
    sat_equationsAt, Model, Sigma.forall]

/-- A lower or upper inequality comparing a variable with the unfolding of a graph in `g`. -/
structure GraphBound (V I : Type*) where
  /-- The bounded variable. -/
  var : V
  /-- Index of the bounding graph. -/
  graph : I
  /-- Whether the graph unfolding is a lower bound (`true`) or an upper bound (`false`). -/
  lower : Bool

/-- Interpret a graph bound under variance `c` and assignment `ρ`. -/
def GraphBound.Holds (c : Fin n → Bool) (g : I → RGraph n) (ρ : V → Tree n)
    (b : GraphBound V I) : Prop :=
  if b.lower then Tree.Le c (g b.graph).unfold (ρ b.var)
  else Tree.Le c (ρ b.var) (g b.graph).unfold

/-- Encode a graph bound as a flat inequality against the graph's root state. -/
def GraphBound.toLit (g : I → RGraph n) (b : GraphBound V I) : LitT n (V ⊕ States g) :=
  if b.lower then .le (.inr ⟨b.graph, (g b.graph).root⟩) (.inl b.var)
  else .le (.inl b.var) (.inr ⟨b.graph, (g b.graph).root⟩)

private theorem root_value (g : I → RGraph n) (i : I) :
    values g ⟨i, (g i).root⟩ = (g i).unfold := rfl

/-- When the graph state variables evaluate to `values g`, `b.toLit` holds if and only if
`b.Holds` holds on the original variables. -/
theorem GraphBound.holds_toLit (c : Fin n → Bool) (g : I → RGraph n)
    (τ : V ⊕ States g → Tree n) (h : τ ∘ Sum.inr = values g) (b : GraphBound V I) :
    HoldsT c τ (b.toLit g) ↔ b.Holds c g (τ ∘ Sum.inl) := by
  have he := congrFun h ⟨b.graph, (g b.graph).root⟩
  simp only [Function.comp_apply, root_value] at he
  cases hb : b.lower <;> simp [GraphBound.toLit, GraphBound.Holds, hb, HoldsT, he]

end DeciENSSE.Core.Full.TopGraphs
