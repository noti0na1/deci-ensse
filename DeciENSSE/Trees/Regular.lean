import DeciENSSE.Trees.Tree

/-! # Regular trees as finite graphs

Unfolding a finite rooted graph yields a tree, which is infinite whenever a cycle is reachable
through constructor states. Outgoing edges from `⊥` or `⊤` states are ignored. The trees
obtained by unfolding finite graphs are precisely the regular trees
(`Characterization.unfold_range_iff`).

## Main declarations

- `RGraph`, `RGraph.walk`, `RGraph.unfold`: finite rooted graphs and their unfoldings.
- `RGraph.unfold_bot`, `RGraph.unfold_top`, `RGraph.unfold_node`: root-case unfoldings.
- `RGraph.reroot`: rerooting a graph at another state.
- `RGraph.allF`, `RGraph.allF_unfold_node`: the one-state graph unfolding to the all-`f` tree.
-/

namespace DeciENSSE

/-- A finite rooted labeled graph presenting a regular tree by unfolding. -/
structure RGraph (n : ℕ) where
  /-- The number of graph states. -/
  size : ℕ
  /-- The distinguished initial state. -/
  root : Fin size
  /-- The symbol emitted at each state. -/
  label : Fin size → Sym
  /-- The successor at each constructor position; successors of leaf states are ignored. -/
  child : Fin size → Fin n → Fin size

namespace RGraph

variable {n : ℕ}

/-- Follow a path starting from a given graph state. -/
def walkFrom (g : RGraph n) (p : Fin g.size) : List (Fin n) → Option (Fin g.size)
  | [] => some p
  | i :: π => if g.label p = Sym.f then walkFrom g (g.child p i) π else none

/-- Follow a path starting from the root state. -/
def walk (g : RGraph n) (π : List (Fin n)) : Option (Fin g.size) :=
  g.walkFrom g.root π

/-- A walk along a concatenation continues from the state reached by the prefix. -/
theorem walkFrom_append (g : RGraph n) (p : Fin g.size) (π ρ : List (Fin n)) :
    g.walkFrom p (π ++ ρ) = (g.walkFrom p π).bind (fun q => g.walkFrom q ρ) := by
  induction π generalizing p with
  | nil => rfl
  | cons i π ih =>
    simp only [List.cons_append, walkFrom]
    split <;> simp_all

/-- A walk advances by one more edge if and only if it reaches a constructor state. -/
theorem walk_append_singleton (g : RGraph n) (π : List (Fin n)) (i : Fin n) :
    g.walk (π ++ [i]) = (g.walk π).bind
      (fun p => if g.label p = Sym.f then some (g.child p i) else none) := by
  simp [walk, walkFrom_append, walkFrom]

/-- Unfold a graph into the tree labeling each path with the label of the state reached by
walking that path from the root. -/
def unfold (g : RGraph n) : Tree n where
  fn π := (g.walk π).map g.label
  wf := by
    refine ⟨by simp [walk, walkFrom], fun π i => ?_⟩
    rw [walk_append_singleton]
    cases h : g.walk π with
    | none => simp
    | some p => by_cases hf : g.label p = Sym.f <;> simp [hf]

/-- The unfolding labels each path with the label of the state reached by walking it. -/
@[simp] theorem unfold_fn (g : RGraph n) (π : List (Fin n)) :
    g.unfold.fn π = (g.walk π).map g.label := rfl

/-- Reroot a graph at another state without changing its transitions or labels. -/
def reroot (g : RGraph n) (p : Fin g.size) : RGraph n := { g with root := p }

/-- The root of the unfolding carries the label of the root state. -/
@[simp] theorem unfold_root (g : RGraph n) :
    g.unfold.fn [] = some (g.label g.root) := rfl

/-- Rerooting preserves graph labels. -/
@[simp] theorem reroot_label (g : RGraph n) (p : Fin g.size) : (g.reroot p).label = g.label := rfl

/-- Rerooting preserves graph transitions. -/
@[simp] theorem reroot_child (g : RGraph n) (p : Fin g.size) : (g.reroot p).child = g.child := rfl

/-- Rerooting sets the root state to `p`. -/
@[simp] theorem reroot_root (g : RGraph n) (p : Fin g.size) : (g.reroot p).root = p := rfl

/-- Rerooting does not affect walks from a given state. -/
theorem walkFrom_reroot (g : RGraph n) (p q : Fin g.size) (π : List (Fin n)) :
    (g.reroot p).walkFrom q π = g.walkFrom q π := by
  induction π generalizing q with
  | nil => rfl
  | cons i π ih =>
    by_cases hf : g.label q = Sym.f
    · simp only [walkFrom, reroot_label, reroot_child, hf, ↓reduceIte]
      exact ih _
    · simp only [walkFrom, reroot_label, hf, ↓reduceIte]
      rfl

/-- A graph whose root state is labeled `⊥` unfolds to `⊥`. -/
theorem unfold_bot (g : RGraph n) (h : g.label g.root = Sym.bot) :
    g.unfold = Tree.bot :=
  (Tree.root_eq_bot_iff _).mp (congrArg some h)

/-- A graph whose root state is labeled `⊤` unfolds to `⊤`. -/
theorem unfold_top (g : RGraph n) (h : g.label g.root = Sym.top) :
    g.unfold = Tree.top :=
  (Tree.root_eq_top_iff _).mp (congrArg some h)

/-- A graph whose root state is labeled `f` unfolds to the constructor node of its rerooted
child unfoldings. -/
theorem unfold_node (g : RGraph n) (h : g.label g.root = Sym.f) :
    g.unfold = Tree.node (fun i => (g.reroot (g.child g.root i)).unfold) := by
  ext1 π
  cases π with
  | nil => exact congrArg some h
  | cons i π =>
    simp only [unfold_fn, walk, Tree.node_fn_cons, walkFrom, ite_eq_left h]
    rw [show (g.reroot (g.child g.root i)).root = g.child g.root i from rfl, walkFrom_reroot]
    rfl

/-- The one-state graph labeled `f` with every edge returning to itself. -/
def allF (n : ℕ) : RGraph n where
  size := 1
  root := 0
  label := fun _ => Sym.f
  child := fun _ _ => 0

/-- Every walk in `allF n` remains at its single state. -/
@[simp] theorem allF_walkFrom (p : Fin 1) (π : List (Fin n)) :
    (allF n).walkFrom p π = some (0 : Fin 1) := by
  induction π generalizing p with
  | nil => exact congrArg some (Subsingleton.elim p 0)
  | cons i π ih => simpa [walkFrom, allF] using ih 0

/-- `allF n` unfolds to the tree labeled `f` at every path. -/
@[simp] theorem allF_unfold_fn (π : List (Fin n)) :
    (allF n).unfold.fn π = some Sym.f := by
  rw [unfold_fn, walk]
  exact congrArg (Option.map (allF n).label) (allF_walkFrom (n := n) 0 π)

/-- `allF n` unfolds to the fixed point `Ω = f(Ω, …, Ω)`. -/
theorem allF_unfold_node :
    (allF n).unfold = Tree.node (fun _ => (allF n).unfold) := by
  ext1 π
  cases π <;> simp only [Tree.node_fn_nil, Tree.node_fn_cons, allF_unfold_fn]

end RGraph

end DeciENSSE
