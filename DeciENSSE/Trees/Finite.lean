import Mathlib.Data.Finset.Lattice.Fold
import DeciENSSE.Trees.Normalization

/-! # Finite trees

Inductive finite trees (`FTree n`) embed injectively into `Tree n`, inheriting the covariant
subtyping order.

## Main declarations

- `FTree`, `FTree.toTree`, `FTree.toTree_injective`: inductive finite trees and their embedding
  into `Tree n`.
- `FTree.normalize`, `FTree.normalize_toTree`: variance normalization on finite trees.
- `FTree.dual`, `FTree.dual_toTree`: leaf duality on finite trees.
- `FTree.height`, `FTree.height_child_lt`, `FTree.length_le_height`: tree height bounding the
  lengths of all paths in the domain.
-/

namespace DeciENSSE

/-- Inductive finite trees over `⊥`, `⊤`, and one constructor of arity `n`. -/
inductive FTree (n : ℕ) where
  /-- The leaf `⊥`. -/
  | bot
  /-- The leaf `⊤`. -/
  | top
  /-- The constructor applied to `n` finite child trees. -/
  | node (children : Fin n → FTree n)

namespace FTree

variable {n : ℕ}

/-- Embed a finite tree as a well-formed partial labeling of paths. -/
def toTree : FTree n → Tree n
  | bot => Tree.bot
  | top => Tree.top
  | node a => Tree.node (fun i => toTree (a i))

/-- The finite tree `⊥` embeds as `Tree.bot`. -/
@[simp] theorem toTree_bot : toTree (bot : FTree n) = Tree.bot := rfl

/-- The finite tree `⊤` embeds as `Tree.top`. -/
@[simp] theorem toTree_top : toTree (top : FTree n) = Tree.top := rfl

/-- A constructor node embeds as the constructor node of its embedded children. -/
@[simp] theorem toTree_node (a : Fin n → FTree n) :
    toTree (node a) = Tree.node (fun i => toTree (a i)) := rfl

/-- Distinct finite trees represent distinct path trees. -/
theorem toTree_injective : Function.Injective (@toTree n) := by
  intro a b h
  induction a generalizing b with
  | bot => cases b <;> simp_all [toTree]
  | top => cases b <;> simp_all [toTree]
  | node a ih =>
    cases b with
    | bot => simp [toTree] at h
    | top => simp [toTree] at h
    | node b =>
      apply congrArg node
      funext i
      exact ih i (congrFun ((Tree.node_eq_node_iff ..).mp h) i)

/-- Finite trees inherit the covariant order of `Tree n`. -/
instance : PartialOrder (FTree n) :=
  PartialOrder.lift toTree toTree_injective

/-- The order on finite trees agrees with the covariant order on their embeddings. -/
@[simp] theorem toTree_le_iff (a b : FTree n) : a.toTree ≤ b.toTree ↔ a ≤ b := Iff.rfl

/-- Normalize a finite tree with initial polarity `p`, exchanging `⊥` and `⊤` at each path `π`
where `Bool.xor p (polarity c π) = true`. -/
def normalize (c : Fin n → Bool) (p : Bool) : FTree n → FTree n
  | .bot => if p then .top else .bot
  | .top => if p then .bot else .top
  | .node a => .node fun i => normalize c (Bool.xor p (c i)) (a i)

/-- Normalizing a finite tree commutes with `toTree`. -/
@[simp] theorem normalize_toTree (c : Fin n → Bool) (p : Bool) (t : FTree n) :
    (normalize c p t).toTree = Tree.normalize c p t.toTree := by
  induction t generalizing p with
  | bot => cases p <;> simp [normalize]
  | top => cases p <;> simp [normalize]
  | node a ih => simp [normalize, ih]

/-- Leaf duality on finite trees: exchange `⊥` and `⊤` at every leaf. -/
def dual (t : FTree n) : FTree n :=
  normalize (fun _ => false) true t

/-- Leaf duality on finite trees commutes with `toTree`. -/
@[simp] theorem dual_toTree (t : FTree n) : t.dual.toTree = Tree.dual t.toTree :=
  normalize_toTree _ _ _

/-! ## Heights of finite trees

The height of a finite tree bounds the length of every path in its domain; this is how a cycle
clash rules out finite solutions (`DeciENSSE.Core.Full.CycleClash.no_finite_solution`) and how
the top-freeness gadget sizes its finite guard (`DeciENSSE.TopFree`). -/

/-- Maximum number of edges from the root to a leaf (with height `0` for `⊥` and `⊤`). -/
def height : FTree n → ℕ
  | .bot | .top => 0
  | .node a => (Finset.univ.sup fun i => (a i).height) + 1

/-- The height of a constructor node is one plus the supremum of its children's heights. -/
@[simp] theorem height_node (a : Fin n → FTree n) :
    (node a).height = (Finset.univ.sup fun i => (a i).height) + 1 := rfl

/-- Every child of a constructor node has strictly smaller height than the node. -/
theorem height_child_lt (a : Fin n → FTree n) (i : Fin n) :
    (a i).height < (node a).height := by
  rw [height_node]
  have hle := Finset.le_sup (f := fun i => (a i).height) (Finset.mem_univ i)
  omega

/-- Every path in the domain of a finite tree has length at most its height. -/
theorem length_le_height {t : FTree n} {π : List (Fin n)}
    (h : (t.toTree.fn π).isSome) : π.length ≤ t.height := by
  induction t generalizing π with
  | bot => cases π <;> simp_all [toTree]
  | top => cases π <;> simp_all [toTree]
  | node a ih =>
    cases π with
    | nil => simp
    | cons i π =>
      have hp := ih i (π := π) (by simpa [toTree] using h)
      have hlt := height_child_lt a i
      simp only [List.length_cons]
      omega

end FTree

end DeciENSSE
