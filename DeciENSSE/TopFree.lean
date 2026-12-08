import DeciENSSE.Semantics
import DeciENSSE.TreeClass
import DeciENSSE.Core.Mixed.Horn.Leaf
import DeciENSSE.Trees.Finite

/-! # Top-free trees and the top-freeness gadget

Let the constructor `f` be covariant. A *guard* of a family of trees is a tree `y` above every
member with `y ≤ f(y, …, y)` (`TopFree.IsGuard`). The inequality `y ≤ f(y, …, y)` forces `y` to be
top-free, so every member of a guarded family is top-free (`TopFree.IsGuard.topFree`). Conversely,
in each of the three tree classes every finite set of top-free trees has a guard in the class:
the regular tree `Ω = f(Ω, …, Ω)` over arbitrary and regular trees, and the full finite tree `T_K`
of maximal height `K` over finite trees. `TopFree.HasGuards C` expresses this property for a class
`C`.

The *top-freeness gadget* introduces one guard variable `g_X` above all visible variables and one
guard variable `g_Z` above all hidden variables, adding `x ≤ g_X` for each visible `x`, `z ≤ g_Z`
for each hidden `z`, and `g ≤ f(g, …, g)` for both guards. It reduces existential entailment over
`{⊥, f}` (with top-free interpretations) to full-signature covariant existential entailment over
`{⊥, f, ⊤}` in the same tree class (`TopFree.existsEntailsTIn_iff_gadget`). The visible carrier
becomes `Option X` and the hidden carrier becomes `Option Z`, with `none` serving as the guard;
the hidden guard must remain hidden because it is chosen after the visible values. The deciders
for `{⊥, f}` in `DeciENSSE.Main`, `DeciENSSE.Flattening`, and `DeciENSSE.Subsumption` are built on
this reduction.

## Main declarations

- `FTree.full`, `FTree.full_le_node`, `FTree.toTree_le_full`, `FTree.isGuard_full`: full finite
  trees `T_K` serving as finite guards.
- `TopFree.IsGuard`, `TopFree.IsGuard.topFree`, `TopFree.isGuard_allF`: guards and the regular
  guard `Ω`.
- `TopFree.HasGuards`, `TopFree.hasGuards_all`, `TopFree.hasGuards_reg`, `TopFree.hasGuards_fin`,
  `TreeClass.hasGuards`: common-guard existence in the three tree classes.
- `TopFree.guard`, `TopFree.gadgetAnte`, `TopFree.gadgetCons`: the gadget translation and its
  linear literal counts (`length_gadgetAnte`, `length_gadgetCons`).
- `TopFree.existsEntailsTIn_iff_gadget`, `existsEntailsT_iff_gadget`,
  `existsEntailsTReg_iff_gadget`, `existsEntailsTFin_iff_gadget`: the gadget reduction.
- `TreeClass.ContainsTopFree`, `TopFree.le_iff_constructor_subset`: top-free class membership and
  constructor-position characterization of the covariant order.
-/

namespace DeciENSSE

open Core.Full

variable {n : ℕ}

/-! ## Full finite trees -/

namespace FTree

/-- The full finite trees `T₀ = ⊥` and `T_{k+1} = f(T_k, …, T_k)`: positions of `T_k` are words
of length at most `k`, labeled `f` strictly below length `k` and `⊥` at length `k`. -/
def full : ℕ → FTree n
  | 0 => bot
  | k + 1 => node fun _ => full k

/-- `T₀ = ⊥`. -/
@[simp] theorem full_zero : (full 0 : FTree n) = bot := rfl

/-- `T_{k+1} = f(T_k, …, T_k)`. -/
@[simp] theorem full_succ (k : ℕ) : (full (k + 1) : FTree n) = node fun _ => full k := rfl

/-- `T_k ≤ T_{k+1} = f(T_k, …, T_k)`. -/
theorem full_le_node (k : ℕ) :
    (full k : FTree n).toTree ≤ Tree.node fun _ => (full k).toTree := by
  induction k with
  | zero => exact Tree.bot_le _
  | succ k ih => simpa using fun _ => ih

/-- Every top-free finite tree of height at most `k` lies below `T_k`. -/
theorem toTree_le_full {a : FTree n} (ha : TopFree a.toTree) {k : ℕ} (hk : a.height ≤ k) :
    a.toTree ≤ (full k).toTree := by
  induction a generalizing k with
  | bot => exact Tree.bot_le _
  | top => exact absurd (by simp) (ha [])
  | node a ih =>
    rw [height_node] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [toTree_node, full_succ, Tree.node_le_node_iff]
    intro i
    exact ih i (fun w => ha (i :: w))
      ((Finset.le_sup (f := fun i => (a i).height) (Finset.mem_univ i)).trans (by omega))

end FTree

namespace TopFree

/-! ## Top-free trees -/

/-- The bottom tree is top-free. -/
@[simp] protected theorem bot : TopFree (Tree.bot : Tree n) := by
  intro w; cases w <;> simp

/-- A constructor tree is top-free if and only if all of its children are top-free. -/
theorem node_iff (a : Fin n → Tree n) : TopFree (Tree.node a) ↔ ∀ i, TopFree (a i) := by
  constructor
  · intro h i w; simpa using h (i :: w)
  · intro h w
    cases w with
    | nil => simp
    | cons i w => simpa using h i w

/-- A tree is top-free if and only if its covariant `⊤`-cone is empty. -/
theorem iff_leaf (t : Tree n) : TopFree t ↔ Core.Mixed.leaf (fun _ => false) t false = ∅ := by
  simp only [Core.Mixed.leaf, normalize_false_variance, AC.topCone, Safety.HasLabel,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · exact fun ht _ p _ hp => ht p hp
  · exact fun h w hw => h w w (List.prefix_refl w) hw

/-- The inequality `y ≤ f(y, …, y)` forces `y` to be top-free: its covariant `⊤`-cone `L`
satisfies `L ⊆ ⋃ᵢ i L` and therefore has no shortest word. -/
theorem of_le_node {y : Tree n} (hy : y ≤ Tree.node fun _ => y) : TopFree y := by
  have hle := ((Core.Mixed.treeLe_iff_leaf (fun _ => false) _ _).mp
    ((treeLe_false_iff_le _ _).mpr hy)).1
  rw [iff_leaf, Set.eq_empty_iff_forall_notMem]
  intro w
  induction w with
  | nil => exact fun hw => Core.Mixed.leaf_node_nil _ _ _ (hle hw)
  | cons i w ih =>
    intro hw
    have hc := hle hw
    rw [Core.Mixed.leaf_node_cons] at hc
    exact ih (by simpa using hc)

/-- Every tree below a top-free tree is top-free. -/
theorem mono {t u : Tree n} (hu : TopFree u) (h : t ≤ u) : TopFree t := by
  rw [iff_leaf] at hu ⊢
  have hle := ((Core.Mixed.treeLe_iff_leaf (fun _ => false) t u).mp
    ((treeLe_false_iff_le _ _).mpr h)).1
  exact Set.subset_empty_iff.mp (hu ▸ hle)

/-! ## Guards -/

/-- `y` is a *guard* of the family `ρ` when `ρ i ≤ y` for every `i` and `y ≤ f(y, …, y)`. -/
def IsGuard {ι : Type*} (ρ : ι → Tree n) (y : Tree n) : Prop :=
  (∀ i, ρ i ≤ y) ∧ y ≤ Tree.node fun _ => y

/-- **Guards force top-freeness.** Every member of a guarded family is top-free. -/
theorem IsGuard.topFree {ι : Type*} {ρ : ι → Tree n} {y : Tree n} (h : IsGuard ρ y) (i : ι) :
    TopFree (ρ i) :=
  (of_le_node h.2).mono (h.1 i)

/-- **The regular guard.** `Ω = f(Ω, …, Ω)` guards every family of top-free trees. -/
theorem isGuard_allF {ι : Type*} {ρ : ι → Tree n} (h : ∀ i, TopFree (ρ i)) :
    IsGuard ρ (RGraph.allF n).unfold := by
  refine ⟨fun i => ?_, le_of_eq RGraph.allF_unfold_node⟩
  rw [← treeLe_false_iff_le, Core.Mixed.treeLe_iff_leaf, Core.Mixed.leaf_allF,
    Core.Mixed.leaf_allF, (iff_leaf _).mp (h i)]
  exact ⟨le_rfl, Set.empty_subset _⟩

/-- **The finite guard.** `T_K` guards every family of top-free finite trees of height at most `K`.
For `n ≥ 1`, `FTree.height` is the maximal length of a position; at arity zero, `f()` has height
`1`. -/
theorem _root_.DeciENSSE.FTree.isGuard_full {ι : Type*} {ρ : ι → FTree n}
    (h : ∀ i, TopFree (ρ i).toTree) {K : ℕ} (hK : ∀ i, (ρ i).height ≤ K) :
    IsGuard (fun i => (ρ i).toTree) (FTree.full K).toTree :=
  ⟨fun i => FTree.toTree_le_full (h i) (hK i), FTree.full_le_node K⟩

/-! ## Guards in the three tree classes -/

/-- A tree class `C` has *common guards* when every finite set of top-free trees in `C` has a
guard in `C`. -/
def HasGuards (C : Tree n → Prop) : Prop :=
  ∀ T : Set (Tree n), T.Finite → (∀ t ∈ T, TopFree t ∧ C t) →
    ∃ y, C y ∧ (∀ t ∈ T, t ≤ y) ∧ y ≤ Tree.node fun _ => y

/-- In a class with common guards, every finite family of top-free trees in the class has a guard in
the class. -/
theorem HasGuards.guard {C : Tree n → Prop} (hC : HasGuards C) {ι : Type*} [Finite ι]
    (ρ : ι → Tree n) (h : ∀ i, TopFree (ρ i) ∧ C (ρ i)) : ∃ y, C y ∧ IsGuard ρ y := by
  obtain ⟨y, hy, hle, hn⟩ := hC (Set.range ρ) (Set.finite_range ρ) (by
    rintro _ ⟨i, rfl⟩; exact h i)
  exact ⟨y, hy, fun i => hle _ ⟨i, rfl⟩, hn⟩

/-- Arbitrary trees admit the common guard `Ω = f(Ω, …, Ω)`. -/
theorem hasGuards_all : HasGuards (fun _ : Tree n => True) := fun T _ hT =>
  have guard := isGuard_allF (ρ := ((↑) : T → Tree n)) fun t => (hT t t.2).1
  ⟨_, trivial, fun t ht => guard.1 ⟨t, ht⟩, guard.2⟩

/-- Regular trees admit the common guard `Ω`, the unfolding of a one-state graph. -/
theorem hasGuards_reg : HasGuards fun t : Tree n => ∃ g : RGraph n, g.unfold = t :=
  fun T _ hT =>
    have guard := isGuard_allF (ρ := ((↑) : T → Tree n)) fun t => (hT t t.2).1
    ⟨_, ⟨_, rfl⟩, fun t ht => guard.1 ⟨t, ht⟩, guard.2⟩

/-- Finite trees admit the common guard `T_K`, where `K` is the maximal height in the set. -/
theorem hasGuards_fin : HasGuards fun t : Tree n => ∃ a : FTree n, a.toTree = t := by
  classical
  intro T hT hTf
  have : Nonempty (FTree n) := ⟨FTree.bot⟩
  choose! a ha using fun t (ht : t ∈ T) => (hTf t ht).2
  let K := hT.toFinset.sup fun t => (a t).height
  have guard := FTree.isGuard_full (ρ := fun t : T => a t) (K := K)
    (fun t => by rw [ha t t.2]; exact (hTf t t.2).1)
    (fun t => Finset.le_sup (f := fun t => (a t).height) (by simp))
  refine ⟨(FTree.full K).toTree, ⟨_, rfl⟩, fun t ht => ?_, guard.2⟩
  simpa only [ha t ht] using guard.1 ⟨t, ht⟩

/-! ## The gadget translation -/

variable {X Z V : Type*}

/-- Guard literals on `vs` with guard variable `g`: `g ≤ f(g, …, g)` and `v ≤ g` for each `v` in
`vs`. -/
def guard (vs : List V) (g : V) : List (LitT n V) :=
  .leF g (fun _ => g) :: vs.map (.le · g)

/-- Guarded antecedent `φ♮` over `Option X`: `φ` on `some`, plus a guard from every listed `x` to
the visible guard variable `none`. -/
def gadgetAnte (xs : List X) (φ : List (LitT n X)) : List (LitT n (Option X)) :=
  φ.map (LitT.map some) ++ guard (xs.map some) none

/-- Guarded consequent `ψ♮` over visible `Option X` and hidden `Option Z`: `ψ` on `some`, plus a
guard from every listed hidden `z` to the hidden guard variable `none`. -/
def gadgetCons (zs : List Z) (ψ : List (LitT n (X ⊕ Z))) :
    List (LitT n (Option X ⊕ Option Z)) :=
  ψ.map (LitT.map (Sum.map some some)) ++ guard (zs.map (.inr ∘ some)) (.inr none)

/-- `gadgetAnte` adds one literal per listed visible variable plus one guard self-bound. -/
@[simp] theorem length_gadgetAnte (xs : List X) (φ : List (LitT n X)) :
    (gadgetAnte xs φ).length = φ.length + xs.length + 1 := by
  simp [gadgetAnte, guard]; omega

/-- `gadgetCons` adds one literal per listed hidden variable plus one guard self-bound. -/
@[simp] theorem length_gadgetCons (zs : List Z) (ψ : List (LitT n (X ⊕ Z))) :
    (gadgetCons zs ψ).length = ψ.length + zs.length + 1 := by
  simp [gadgetCons, guard]; omega

/-- Guard literals hold if and only if the guard variable holds a guard of the listed variables. -/
theorem satT_guard (ρ : V → Tree n) (vs : List V) (g : V) :
    SatT (fun _ => false) ρ (guard vs g) ↔
      (∀ v ∈ vs, ρ v ≤ ρ g) ∧ ρ g ≤ Tree.node fun _ => ρ g := by
  simp [guard, SatT, HoldsT, Function.comp_def, and_comm]

/-- Satisfaction of `φ♮` when every visible variable appears in `xs`. -/
theorem satT_gadgetAnte {xs : List X} (hxs : ∀ x, x ∈ xs) (φ : List (LitT n X))
    (ρ : Option X → Tree n) :
    SatT (fun _ => false) ρ (gadgetAnte xs φ) ↔
      SatT (fun _ => false) (ρ ∘ some) φ ∧ IsGuard (ρ ∘ some) (ρ none) := by
  simp [gadgetAnte, satT_guard, IsGuard, hxs]

/-- Satisfaction of `ψ♮` when every hidden variable appears in `zs`. -/
theorem satT_gadgetCons {zs : List Z} (hzs : ∀ z, z ∈ zs) (ψ : List (LitT n (X ⊕ Z)))
    (ρ : Option X → Tree n) (σ : Option Z → Tree n) :
    SatT (fun _ => false) (Sum.elim ρ σ) (gadgetCons zs ψ) ↔
      SatT (fun _ => false) (Sum.elim (ρ ∘ some) (σ ∘ some)) ψ ∧
        IsGuard (σ ∘ some) (σ none) := by
  simp [gadgetCons, satT_guard, IsGuard, hzs, Sum.elim_comp_map]

/-- Extend an assignment to `Option X` by placing guard value `y` at `none`. -/
def withGuard (ρ : X → Tree n) (y : Tree n) : Option X → Tree n :=
  fun o => o.elim y ρ

/-- `withGuard` agrees with `ρ` on original variables. -/
@[simp] theorem withGuard_some (ρ : X → Tree n) (y : Tree n) : withGuard ρ y ∘ some = ρ := rfl

/-- `withGuard` assigns `y` to the guard variable `none`. -/
@[simp] theorem withGuard_none (ρ : X → Tree n) (y : Tree n) : withGuard ρ y none = y := rfl

/-- Extending a class-`C` assignment by a class-`C` guard stays in `C`. -/
theorem withGuard_mem {C : Tree n → Prop} {ρ : X → Tree n} {y : Tree n} (hρ : ∀ x, C (ρ x))
    (hy : C y) : ∀ o, C (withGuard ρ y o) := by
  rintro (_ | x)
  exacts [hy, hρ x]

/-! ## The gadget reduction -/

/-- A type covered by a list is finite. -/
theorem finite_of_forall_mem {l : List V} (h : ∀ v, v ∈ l) : Finite V :=
  Finite.of_surjective l.get fun v => List.mem_iff_get.mp (h v)

/-- **The gadget theorem.** In any tree class `C` with common guards, covariant existential
entailment restricted to top-free trees in `C` is equivalent to covariant existential entailment
over `C` for the guarded systems `(φ♮, ψ♮)`. -/
theorem existsEntailsTIn_iff_gadget {C : Tree n → Prop} (hC : HasGuards C)
    {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z} (hzs : ∀ z, z ∈ zs)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTIn (fun t => TopFree t ∧ C t) (fun _ => false) φ ψ ↔
      ExistsEntailsTIn C (fun _ => false) (gadgetAnte xs φ) (gadgetCons zs ψ) := by
  have : Finite X := finite_of_forall_mem hxs
  have : Finite Z := finite_of_forall_mem hzs
  constructor
  · intro H ρ hρ hs
    obtain ⟨hφ, hg⟩ := (satT_gadgetAnte hxs φ ρ).mp hs
    obtain ⟨σ, hσ, hψ⟩ := H (ρ ∘ some) (fun x => ⟨hg.topFree x, hρ _⟩) hφ
    obtain ⟨y, hyC, hy⟩ := hC.guard σ hσ
    exact ⟨withGuard σ y, withGuard_mem (fun z => (hσ z).2) hyC,
      (satT_gadgetCons hzs ψ ρ _).mpr ⟨hψ, hy⟩⟩
  · intro H ρ hρ hs
    obtain ⟨y, hyC, hy⟩ := hC.guard ρ hρ
    obtain ⟨σ, hσ, hψ⟩ := H (withGuard ρ y) (withGuard_mem (fun x => (hρ x).2) hyC)
      ((satT_gadgetAnte hxs φ _).mpr ⟨hs, hy⟩)
    obtain ⟨hψ, hg⟩ := (satT_gadgetCons hzs ψ _ σ).mp hψ
    exact ⟨σ ∘ some, fun z => ⟨hg.topFree z, hσ _⟩, hψ⟩

/-- The gadget theorem over arbitrary trees. -/
theorem existsEntailsT_iff_gadget {xs : List X} (hxs : ∀ x, x ∈ xs)
    {zs : List Z} (hzs : ∀ z, z ∈ zs) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTIn TopFree (fun _ => false) φ ψ ↔
      ExistsEntailsT (fun _ => false) (gadgetAnte xs φ) (gadgetCons zs ψ) := by
  have h := existsEntailsTIn_iff_gadget hasGuards_all hxs hzs φ ψ
  simp only [and_true] at h
  exact h

/-- The gadget theorem over regular trees. -/
theorem existsEntailsTReg_iff_gadget {xs : List X} (hxs : ∀ x, x ∈ xs)
    {zs : List Z} (hzs : ∀ z, z ∈ zs) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTIn (fun t => TopFree t ∧ ∃ g : RGraph n, g.unfold = t) (fun _ => false) φ ψ ↔
      ExistsEntailsTReg (fun _ => false) (gadgetAnte xs φ) (gadgetCons zs ψ) :=
  (existsEntailsTIn_iff_gadget hasGuards_reg hxs hzs φ ψ).trans
    (TreeClass.regular.existsEntailsTIn_iff_presentation _ _ _)

/-- The gadget theorem over finite trees. -/
theorem existsEntailsTFin_iff_gadget {xs : List X} (hxs : ∀ x, x ∈ xs)
    {zs : List Z} (hzs : ∀ z, z ∈ zs) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTIn (fun t => TopFree t ∧ ∃ a : FTree n, a.toTree = t) (fun _ => false) φ ψ ↔
      ExistsEntailsTFin (fun _ => false) (gadgetAnte xs φ) (gadgetCons zs ψ) :=
  (existsEntailsTIn_iff_gadget hasGuards_fin hxs hzs φ ψ).trans
    (TreeClass.finite.existsEntailsTIn_iff_presentation _ _ _)

/-! ## Constructor positions -/

/-- Inclusion of constructor positions implies the covariant order when the lower tree is
top-free. -/
theorem le_of_constructor_subset {t u : Tree n} (ht : TopFree t)
    (h : ∀ w, t.fn w = some Sym.f → u.fn w = some Sym.f) : t ≤ u := by
  intro w a b ha hb
  cases a with
  | bot => exact Sym.bot_le _
  | top => exact False.elim (ht w ha)
  | f =>
    have hbEq : b = Sym.f := Option.some.inj (hb.symm.trans (h w ha))
    subst hbEq
    exact le_rfl

/-- Below a top-free tree, every constructor position of `t` is also a constructor position of `u`.
-/
theorem constructor_subset_of_le {t u : Tree n} (hu : TopFree u) (h : t ≤ u) :
    ∀ w, t.fn w = some Sym.f → u.fn w = some Sym.f := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro ht
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp u.root_isSome
    have he := h [] Sym.f b ht hb
    cases b with
    | bot => simp at he
    | f => exact hb
    | top => exact False.elim (hu [] hb)
  | append_singleton w i ih =>
    intro ht
    have htf : t.fn w = some Sym.f := (t.child_isSome_iff w i).mp (by simp [ht])
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((u.child_isSome_iff w i).mpr (ih htf))
    have he := h (w ++ [i]) Sym.f b ht hb
    cases b with
    | bot => simp at he
    | f => exact hb
    | top => exact False.elim (hu _ hb)

/-- On top-free trees, the covariant order coincides with inclusion of constructor positions. -/
theorem le_iff_constructor_subset {t u : Tree n} (ht : TopFree t) (hu : TopFree u) :
    t ≤ u ↔ ∀ w, t.fn w = some Sym.f → u.fn w = some Sym.f :=
  ⟨constructor_subset_of_le hu, le_of_constructor_subset ht⟩

end TopFree

/-! ## Top-free trees in the three tree classes -/

namespace TreeClass

/-- Membership predicate for the top-free trees of a tree class, matching the `{⊥, f}` semantics. -/
def ContainsTopFree : TreeClass → Tree n → Prop
  | arbitrary => TopFree
  | regular => fun t => TopFree t ∧ ∃ g : RGraph n, g.unfold = t
  | finite => fun t => TopFree t ∧ ∃ a : FTree n, a.toTree = t

/-- `D.ContainsTopFree` is the intersection of `TopFree` and `D.Contains`. -/
theorem containsTopFree_eq (D : TreeClass) :
    (D.ContainsTopFree : Tree n → Prop) = fun t => TopFree t ∧ D.Contains t := by
  cases D <;> funext t <;> simp [ContainsTopFree, Contains]

/-- Each of the three tree classes has common guards. -/
theorem hasGuards : (D : TreeClass) → TopFree.HasGuards (D.Contains (n := n))
  | arbitrary => TopFree.hasGuards_all
  | regular => TopFree.hasGuards_reg
  | finite => TopFree.hasGuards_fin

end TreeClass

end DeciENSSE
