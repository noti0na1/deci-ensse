import DeciENSSE.Trees.Finite
import DeciENSSE.Trees.Order
import DeciENSSE.Trees.Regular

/-! # Trees of arity zero

At arity zero, a tree is determined by its root label: it is `⊥`, `f()`, or `⊤`. Every such tree
is both finite and regular, and the subtyping order under every variance coincides with the chain
order `⊥ < f < ⊤` on root labels.

## Main declarations

- `ofSym`, `toSym`, `treeEquiv`: equivalence between nullary trees and `Sym`.
- `treeLe_zero_iff`: nullary subtyping coincides with the label order on roots.
- `toTree_zero_surjective`, `unfold_zero_surjective`: every nullary tree is presented by a
  finite tree and by a finite graph.
-/

namespace DeciENSSE.Support.Nullary

open Tree

/-- The unique variance vector at arity zero is the all-covariant one. -/
theorem variance_zero (c : Fin 0 → Bool) : c = fun _ => false :=
  funext fun i => i.elim0

/-- Every nullary constructor node is `f()`. -/
theorem node_zero_eq (a : Fin 0 → Tree 0) : node a = node Fin.elim0 := by
  congr 1
  funext i
  exact i.elim0

/-- Every tree of arity zero is `⊥`, `f()`, or `⊤`. -/
theorem tree_zero_cases (t : Tree 0) : t = bot ∨ t = top ∨ t = node Fin.elim0 := by
  rcases t.eq_bot_or_eq_top_or_node with h | h | ⟨a, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (node_zero_eq a))

/-- A tree of arity zero is determined by its root label. -/
theorem tree_zero_ext {t u : Tree 0} (h : t.fn [] = u.fn []) : t = u := by
  ext1 π
  cases π with
  | nil => exact h
  | cons i _ => exact i.elim0

/-- The nullary tree with a given root label. -/
def ofSym : Sym → Tree 0
  | .bot => bot
  | .f => node Fin.elim0
  | .top => top

/-- The root label of a nullary tree. -/
def toSym (t : Tree 0) : Sym := t.rootLabel

/-- `ofSym` maps `⊥` to `Tree.bot`. -/
@[simp] theorem ofSym_bot : ofSym Sym.bot = bot := rfl

/-- `ofSym` maps `f` to `f()`. -/
@[simp] theorem ofSym_f : ofSym Sym.f = node Fin.elim0 := rfl

/-- `ofSym` maps `⊤` to `Tree.top`. -/
@[simp] theorem ofSym_top : ofSym Sym.top = top := rfl

/-- `ofSym s` has root label `s`. -/
@[simp] theorem ofSym_fn_nil (s : Sym) : (ofSym s).fn [] = some s := by
  cases s <;> rfl

/-- The root label of `⊥` is `Sym.bot`. -/
@[simp] theorem toSym_bot : toSym (bot : Tree 0) = Sym.bot := rfl

/-- The root label of `⊤` is `Sym.top`. -/
@[simp] theorem toSym_top : toSym (top : Tree 0) = Sym.top := rfl

/-- The root label of a constructor node is `Sym.f`. -/
@[simp] theorem toSym_node (a : Fin 0 → Tree 0) : toSym (node a) = Sym.f := rfl

/-- `toSym` is a left inverse of `ofSym`. -/
@[simp] theorem toSym_ofSym (s : Sym) : toSym (ofSym s) = s := by
  cases s <;> rfl

/-- `ofSym` is a left inverse of `toSym`. -/
@[simp] theorem ofSym_toSym (t : Tree 0) : ofSym (toSym t) = t := by
  rcases tree_zero_cases t with rfl | rfl | rfl <;> rfl

/-- `ofSym` is surjective: every nullary tree has the form `ofSym s`. -/
theorem ofSym_surjective : Function.Surjective ofSym :=
  fun t => ⟨toSym t, ofSym_toSym t⟩

/-- Distinct labels yield distinct nullary trees. -/
theorem ofSym_injective : Function.Injective ofSym :=
  fun _ _ h => by simpa using congrArg toSym h

/-- `ofSym a = ofSym b` if and only if `a = b`. -/
@[simp] theorem ofSym_inj {a b : Sym} : ofSym a = ofSym b ↔ a = b :=
  ofSym_injective.eq_iff

/-- Nullary trees are equivalent to the three-element chain `Sym`. -/
def treeEquiv : Tree 0 ≃ Sym where
  toFun := toSym
  invFun := ofSym
  left_inv := ofSym_toSym
  right_inv := toSym_ofSym

/-- On `ofSym a` and `ofSym b`, the variance order coincides with the order on `Sym`. -/
@[simp] theorem treeLe_ofSym_iff (c : Fin 0 → Bool) (a b : Sym) :
    Tree.Le c (ofSym a) (ofSym b) ↔ a ≤ b := by
  rw [variance_zero c, treeLe_false_iff_le]
  cases a <;> cases b <;> simp

/-- On `Tree 0`, `Tree.Le c` is the chain order on root labels. -/
theorem treeLe_zero_iff (c : Fin 0 → Bool) (t u : Tree 0) :
    Tree.Le c t u ↔ toSym t ≤ toSym u := by
  rw [← treeLe_ofSym_iff c, ofSym_toSym, ofSym_toSym]

/-- The inductive finite nullary tree with a given root label. -/
def ftreeOfSym : Sym → FTree 0
  | .bot => .bot
  | .f => .node Fin.elim0
  | .top => .top

/-- `ftreeOfSym s` embeds to `ofSym s`. -/
@[simp] theorem ftreeOfSym_toTree (s : Sym) : (ftreeOfSym s).toTree = ofSym s := by
  cases s with
  | bot => rfl
  | f => exact node_zero_eq _
  | top => rfl

/-- Every nullary tree is finite. -/
theorem toTree_zero_surjective : Function.Surjective (@FTree.toTree 0) :=
  fun t => ⟨ftreeOfSym (toSym t), by simp⟩

/-- The unfolding of a nullary graph is determined by its root label. -/
theorem rGraph_unfold_zero (g : RGraph 0) : g.unfold = ofSym (g.label g.root) :=
  tree_zero_ext (by rw [RGraph.unfold_root, ofSym_fn_nil])

/-- The one-state nullary graph with a given root label. -/
def rGraphOfSym (s : Sym) : RGraph 0 where
  size := 1
  root := 0
  label := fun _ => s
  child := fun _ i => i.elim0

/-- `rGraphOfSym s` unfolds to `ofSym s`. -/
@[simp] theorem rGraphOfSym_unfold (s : Sym) : (rGraphOfSym s).unfold = ofSym s :=
  rGraph_unfold_zero _

/-- Every nullary tree is regular. -/
theorem unfold_zero_surjective : Function.Surjective (@RGraph.unfold 0) :=
  fun t => ⟨rGraphOfSym (toSym t), by simp⟩

end DeciENSSE.Support.Nullary
