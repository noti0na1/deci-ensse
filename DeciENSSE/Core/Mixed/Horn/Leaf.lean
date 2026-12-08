import DeciENSSE.Core.Full.AC
import DeciENSSE.Core.Full.Basic
import DeciENSSE.Trees.Normalization

/-! # Leaf cones for arbitrary variance

After variance normalization, the two signed leaf cones of a tree `t` record where extreme leaves
appear:

- sign `false` (`+`) gives the `⊤`-cone `leaf c t false`, consisting of paths along which
  `Tree.normalize c false t` has a `⊤`-labeled prefix;
- sign `true` (`-`) gives the `⊥`-cone `leaf c t true`, consisting of paths along which
  `Tree.normalize c false t` has a `⊥`-labeled prefix (`leaf_minus`).

Both cones are closed under right extension and are disjoint (`LeafPair`). They uniquely determine
the tree at every arity (`leaf_decode`, `leaf_injective`), and the variance-indexed order `Tree.Le`
is inclusion of `⊤`-cones together with reverse inclusion of `⊥`-cones (`treeLe_iff_leaf`).

This module opens `DeciENSSE.Core.Mixed`, which implements the decision procedure for the full
signature at arbitrary variance across five subpackages: `DeciENSSE.Core.Mixed.Horn`,
`DeciENSSE.Core.Mixed.Summaries`, `DeciENSSE.Core.Mixed.Unit`, `DeciENSSE.Core.Mixed.Extract`, and
`DeciENSSE.Core.Mixed.Classes`.

## Main declarations

- `leaf`, `ExtensionClosed`, `LeafPair`: signed leaf cones and valid cone pairs.
- `decode`, `leaf_decode`, `leaf_injective`: realization of leaf pairs as unique trees.
- `treeLe_iff_leaf`, `leaf_dual`: tree order and duality in terms of leaf cones.
- `node_treeLe_iff_leaf`, `treeLe_node_iff_leaf`: constructor bounds on leaf cones.
- `leaf_node_cons`, `leaf_root_bot`, `leaf_root_top`, `leaf_allF`: cones of constructors, extreme
  leaves, and the all-constructor tree.
- `allF_not_finite`: the all-constructor tree is not finite at positive arity.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ}

/-- The leaf cone of sign `s`: the paths along which `Tree.normalize c s t` has a `⊤`-labeled
prefix. Sign `false` yields the `⊤`-cone; sign `true` yields the `⊥`-cone (`leaf_minus`). -/
def leaf (c : Fin n → Bool) (t : Tree n) (s : Bool) : Set (List (Fin n)) :=
  {w | AC.topCone (Tree.normalize c s t) w}

/-- A path belongs to the `⊥`-cone if and only if `Tree.normalize c false t` has a `⊥`-labeled
prefix along it, equivalently if and only if it lies outside `AC.nonBotCone`. -/
theorem leaf_minus (c : Fin n → Bool) (t : Tree n) (w : List (Fin n)) :
    w ∈ leaf c t true ↔ w ∉ AC.nonBotCone (Tree.normalize c false t) := by
  simp only [leaf, Set.mem_ofPred, normalize_true, AC.topCone_dual]

/-- Dualizing a tree swaps its two signed leaf cones. -/
theorem leaf_dual (c : Fin n → Bool) (t : Tree n) (s : Bool) :
    leaf c (Tree.dual t) s = leaf c t (!s) := by
  simp only [leaf, normalize_dual]

/-- A set of paths is extension-closed when membership persists under arbitrary right extensions. -/
def ExtensionClosed (A : Set (List (Fin n))) : Prop := ∀ u v, u ∈ A → u ++ v ∈ A

/-- The complement of an extension-closed set is prefix-closed. -/
theorem ExtensionClosed.compl_mem_tree {A : Set (List (Fin n))} (h : ExtensionClosed A) :
    Aᶜ ∈ Descriptive.tree (Fin n) :=
  fun u a hu hA => hu (h u [a] hA)

/-- A pair of disjoint, extension-closed sets of paths representing the two leaf cones of a tree. -/
structure LeafPair (n : ℕ) where
  /-- The `⊤`-cone (`false`) and the `⊥`-cone (`true`). -/
  cone : Bool → Set (List (Fin n))
  /-- Both cones are closed under right extension. -/
  extension : ∀ s, ExtensionClosed (cone s)
  /-- No path belongs to both cones. -/
  disjoint : ∀ w, w ∈ cone false → w ∈ cone true → False

/-- Signed leaf cones are extension-closed. -/
theorem leaf_extension (c : Fin n → Bool) (t : Tree n) (s : Bool) :
    ExtensionClosed (leaf c t s) := by
  intro u v h
  obtain ⟨p, ⟨z, hz⟩, hp⟩ := h
  exact ⟨p, ⟨z ++ v, by simpa [List.append_assoc] using congrArg (fun q => q ++ v) hz⟩, hp⟩

/-- No path belongs to both signed leaf cones of a tree. -/
theorem leaf_disjoint (c : Fin n → Bool) (t : Tree n) (w : List (Fin n)) :
    w ∈ leaf c t false → w ∈ leaf c t true → False := fun hp hm =>
  (leaf_minus c t w).mp hm (AC.topCone_subset_nonBotCone _ _ hp)

/-- Complementing the two leaf cones yields an `AC.Pair` of prefix-closed sets. -/
def LeafPair.toAC (p : LeafPair n) : AC.Pair n where
  nonBot := ⟨(p.cone true)ᶜ, (p.extension true).compl_mem_tree⟩
  nonTop := ⟨(p.cone false)ᶜ, (p.extension false).compl_mem_tree⟩
  cover w := by
    classical
    by_cases hp : w ∈ p.cone false
    · exact Or.inl (fun hm => p.disjoint w hp hm)
    · exact Or.inr hp

/-- Realize a `LeafPair` as a tree under variance `c`. -/
noncomputable def decode (c : Fin n → Bool) (p : LeafPair n) : Tree n :=
  Tree.normalize c false (AC.realize p.toAC)

/-- Realizing a `LeafPair` recovers both signed leaf cones. -/
@[simp] theorem leaf_decode (c : Fin n → Bool) (p : LeafPair n) (s : Bool) :
    leaf c (decode c p) s = p.cone s := by
  classical
  ext w
  cases s with
  | false =>
    change AC.topCone (Tree.normalize c false (Tree.normalize c false _)) w ↔ _
    rw [normalize_involutive, (AC.realize_observations p.toAC w).2]
    simp [LeafPair.toAC]
  | true =>
    rw [leaf_minus]
    simp [decode, LeafPair.toAC]

/-- The variance-indexed order is inclusion of `⊤`-cones and reverse inclusion of `⊥`-cones. -/
theorem treeLe_iff_leaf (c : Fin n → Bool) (t u : Tree n) :
    Tree.Le c t u ↔ leaf c t false ⊆ leaf c u false ∧ leaf c u true ⊆ leaf c t true := by
  rw [treeLe_iff_normalize, cov_le_iff_safe]
  constructor
  · intro h
    constructor
    · intro w hw
      exact (h w).1 hw
    · intro w hw
      have hm : ∀ t, w ∈ leaf c t true ↔ Safety.HasLabel (Tree.normalize c false t) w Sym.bot :=
        fun t => by classical simpa using leaf_minus c t w
      exact (hm t).mpr ((h w).2 ((hm u).mp hw))
  · rintro ⟨hp, hm⟩ w
    constructor
    · exact hp (a := w)
    · classical
      simpa only [leaf_minus, AC.nonBotCone_mem, not_not] using hm (a := w)

/-- Signed leaf cones uniquely determine a tree. -/
theorem leaf_injective (c : Fin n → Bool) {t u : Tree n}
    (h : ∀ s, leaf c t s = leaf c u s) : t = u :=
  treeLe_antisymm (c := c)
    ((treeLe_iff_leaf c t u).mpr (by simp [h]))
    ((treeLe_iff_leaf c u t).mpr (by simp [h]))

/-- The `⊥`-cone of `⊥` contains every path and its `⊤`-cone is empty. -/
@[simp] theorem leaf_bot (c : Fin n → Bool) (s : Bool) (w : List (Fin n)) :
    w ∈ leaf c Tree.bot s ↔ s = true := by
  cases s <;> simp [leaf]

/-- The `⊤`-cone of `⊤` contains every path and its `⊥`-cone is empty. -/
@[simp] theorem leaf_top (c : Fin n → Bool) (s : Bool) (w : List (Fin n)) :
    w ∈ leaf c Tree.top s ↔ s = false := by
  cases s <;> simp [leaf]

/-- A constructor tree has neither leaf label at its root. -/
@[simp] theorem leaf_node_nil (c : Fin n → Bool) (a : Fin n → Tree n) (s : Bool) :
    [] ∉ leaf c (Tree.node a) s := by
  simp [leaf, AC.topCone]

/-- Descending into child `i` of a constructor shifts the sign by `c i`. -/
@[simp] theorem leaf_node_cons (c : Fin n → Bool) (a : Fin n → Tree n)
    (s : Bool) (i : Fin n) (w : List (Fin n)) :
    i :: w ∈ leaf c (Tree.node a) s ↔ w ∈ leaf c (a i) (Bool.xor s (c i)) := by
  simp only [leaf, Set.mem_ofPred_eq, AC.topCone, normalize_node,
    Safety.hasLabel_node_cons _ _ _ Sym.top (by decide)]

/-- The empty path belongs to the `⊥`-cone if and only if the tree is `⊥`. -/
@[simp] theorem leaf_root_bot (c : Fin n → Bool) (t : Tree n) :
    [] ∈ leaf c t true ↔ t = Tree.bot := by
  classical
  rw [leaf_minus]
  simp

/-- The empty path belongs to the `⊤`-cone if and only if the tree is `⊤`. -/
@[simp] theorem leaf_root_top (c : Fin n → Bool) (t : Tree n) :
    [] ∈ leaf c t false ↔ t = Tree.top := by
  simp [leaf, AC.topCone]

/-- Lower constructor bound `f(a) ≤_c t` expressed on leaf cones. -/
theorem node_treeLe_iff_leaf (c : Fin n → Bool) (a : Fin n → Tree n) (t : Tree n) :
    Tree.Le c (Tree.node a) t ↔
      (∀ i w, w ∈ leaf c (a i) (c i) → i :: w ∈ leaf c t false) ∧
      (∀ i w, i :: w ∈ leaf c t true → w ∈ leaf c (a i) (!c i)) ∧ [] ∉ leaf c t true := by
  rw [treeLe_iff_leaf]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i w hw => h₁ (by simpa using hw), fun i w hw => by simpa using h₂ hw,
      fun hw => leaf_node_nil c a true (h₂ hw)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    constructor
    · rintro (_ | ⟨i, w⟩) hw
      · exact absurd hw (leaf_node_nil c a false)
      · exact h₁ i w (by simpa using hw)
    · rintro (_ | ⟨i, w⟩) hw
      · exact absurd hw h₃
      · simpa using h₂ i w hw

/-- Upper constructor bound `t ≤_c f(a)` expressed on leaf cones. -/
theorem treeLe_node_iff_leaf (c : Fin n → Bool) (t : Tree n) (a : Fin n → Tree n) :
    Tree.Le c t (Tree.node a) ↔
      (∀ i w, i :: w ∈ leaf c t false → w ∈ leaf c (a i) (c i)) ∧
      (∀ i w, w ∈ leaf c (a i) (!c i) → i :: w ∈ leaf c t true) ∧ [] ∉ leaf c t false := by
  rw [treeLe_iff_leaf]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i w hw => by simpa using h₁ hw, fun i w hw => h₂ (by simpa using hw),
      fun hw => leaf_node_nil c a false (h₁ hw)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    constructor
    · rintro (_ | ⟨i, w⟩) hw
      · exact absurd hw h₃
      · simpa using h₁ i w hw
    · rintro (_ | ⟨i, w⟩) hw
      · exact absurd hw (leaf_node_nil c a true)
      · exact h₂ i w (by simpa using hw)

/-- The all-constructor tree has empty `⊤`- and `⊥`-cones. -/
@[simp] theorem leaf_allF (c : Fin n → Bool) (s : Bool) :
    leaf c (RGraph.allF n).unfold s = ∅ := by
  have h : ∀ (w : List (Fin n)) s, w ∉ leaf c (RGraph.allF n).unfold s := by
    intro w
    induction w with
    | nil =>
      intro s
      rw [RGraph.allF_unfold_node]
      exact leaf_node_nil c _ s
    | cons i w ih =>
      intro s
      rw [RGraph.allF_unfold_node, leaf_node_cons]
      exact ih _
  ext w
  simp [h]

/-- At positive arity, the all-constructor tree has an infinite branch and therefore no finite tree
realizes it. -/
theorem allF_not_finite (i : Fin n) :
    ¬ ∃ a : FTree n, a.toTree = (RGraph.allF n).unfold := by
  rintro ⟨a, ha⟩
  induction a with
  | bot =>
    rw [FTree.toTree_bot, RGraph.allF_unfold_node] at ha
    exact Tree.node_ne_bot _ ha.symm
  | top =>
    rw [FTree.toTree_top, RGraph.allF_unfold_node] at ha
    exact Tree.node_ne_top _ ha.symm
  | node a ih =>
    rw [FTree.toTree_node, RGraph.allF_unfold_node] at ha
    exact ih i (congrFun ((Tree.node_eq_node_iff _ _).mp ha) i)

end DeciENSSE.Core.Mixed
