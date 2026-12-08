import DeciENSSE.Trees.Sym

/-! # Finite and infinite trees

A tree over a constructor of arity `n` is a partial labeling of paths in `List (Fin n)` by
`⊥`, `f`, and `⊤`: the root path `[]` is labeled, and a child path `π ++ [i]` is labeled if and
only if `π` is labeled `f`. At arity zero, a constructor node `f()` has no children. The
covariant subtyping order compares labels at all shared paths.

## Main declarations

- `Tree`, `Tree.bot`, `Tree.top`, `Tree.node`: trees and their three root forms.
- `Tree.rootLabel`, `Tree.eq_bot_or_eq_top_or_node`, `Tree.node_eq_node_iff`: root inspection
  and constructor injectivity.
- `Tree.subtree`, `Tree.branch`: subtrees at paths and children of constructor nodes.
- `Tree.CovLe`, the `PartialOrder` instance, `Tree.le_iff_root_cases`: the covariant order.
-/

namespace DeciENSSE

/-- A finite or infinite tree represented by a well-formed partial labeling of paths. -/
structure Tree (n : ℕ) where
  /-- The optional label at each path. -/
  fn : List (Fin n) → Option Sym
  /-- The root is labeled, and exactly constructor-labeled paths have children. -/
  wf : fn [] ≠ none ∧ ∀ π i, (fn (π ++ [i])).isSome ↔ fn π = some Sym.f

namespace Tree

variable {n : ℕ}

/-- Two trees are equal if and only if they assign the same optional label to every path. -/
@[ext] theorem ext {t u : Tree n} (h : ∀ π, t.fn π = u.fn π) : t = u := by
  cases t
  cases u
  congr
  funext π
  exact h π

/-- Every tree is labeled at the root. -/
theorem root_isSome (t : Tree n) : (t.fn []).isSome :=
  Option.isSome_iff_ne_none.mpr t.wf.1

/-- The root label of a tree (`getD` is total, and the root is always labeled). -/
def rootLabel (t : Tree n) : Sym :=
  (t.fn []).getD Sym.bot

/-- The label at the empty path is `some t.rootLabel`. -/
theorem fn_nil_eq_rootLabel (t : Tree n) : t.fn [] = some t.rootLabel := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp t.root_isSome
  simp [rootLabel, ha]

/-- The child `π ++ [i]` lies in the domain if and only if `π` is labeled `f`. -/
theorem child_isSome_iff (t : Tree n) (π : List (Fin n)) (i : Fin n) :
    (t.fn (π ++ [i])).isSome ↔ t.fn π = some Sym.f :=
  t.wf.2 π i

/-- Every prefix of a path in the domain lies in the domain. -/
theorem domain_append_left (t : Tree n) (π ρ : List (Fin n))
    (h : (t.fn (π ++ ρ)).isSome) : (t.fn π).isSome := by
  induction ρ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ρ i ih =>
    have hf : t.fn (π ++ ρ) = some Sym.f :=
      (t.child_isSome_iff (π ++ ρ) i).mp (by simpa [List.append_assoc] using h)
    exact ih (by simp [hf])

/-- Every proper prefix of a path in the domain is labeled `f`. -/
theorem label_eq_f_of_proper_prefix (t : Tree n) {π ρ : List (Fin n)}
    (hprefix : π.IsPrefix ρ) (hne : π ≠ ρ) (h : (t.fn ρ).isSome) :
    t.fn π = some Sym.f := by
  obtain ⟨σ, rfl⟩ := hprefix
  cases σ with
  | nil => simp at hne
  | cons i σ =>
    apply (t.child_isSome_iff π i).mp
    exact t.domain_append_left (π ++ [i]) σ (by simpa [List.append_assoc] using h)

/-- The least tree, consisting of a single bottom leaf `⊥`. -/
def bot : Tree n where
  fn
    | [] => some Sym.bot
    | _ :: _ => none
  wf := by
    refine ⟨by simp, fun π i => ?_⟩
    cases π <;> simp

/-- The greatest tree, consisting of a single top leaf `⊤`. -/
def top : Tree n where
  fn
    | [] => some Sym.top
    | _ :: _ => none
  wf := by
    refine ⟨by simp, fun π i => ?_⟩
    cases π <;> simp

/-- The constructor node applied to an indexed family of child trees. -/
def node (a : Fin n → Tree n) : Tree n where
  fn
    | [] => some Sym.f
    | i :: π => (a i).fn π
  wf := by
    refine ⟨by simp, fun π i => ?_⟩
    cases π with
    | nil => simpa using (a i).root_isSome
    | cons j π => exact (a j).child_isSome_iff π i

/-- The root of `⊥` is labeled `⊥`. -/
@[simp] theorem bot_fn_nil : (bot : Tree n).fn [] = some Sym.bot := rfl

/-- `⊥` has no nonempty path in its domain. -/
@[simp] theorem bot_fn_cons (i : Fin n) (π : List (Fin n)) :
    (bot : Tree n).fn (i :: π) = none := rfl

/-- The root of `⊤` is labeled `⊤`. -/
@[simp] theorem top_fn_nil : (top : Tree n).fn [] = some Sym.top := rfl

/-- `⊤` has no nonempty path in its domain. -/
@[simp] theorem top_fn_cons (i : Fin n) (π : List (Fin n)) :
    (top : Tree n).fn (i :: π) = none := rfl

/-- The root of a constructor node is labeled `f`. -/
@[simp] theorem node_fn_nil (a : Fin n → Tree n) : (node a).fn [] = some Sym.f := rfl

/-- Path `i :: π` in a constructor node is path `π` in its `i`-th child. -/
@[simp] theorem node_fn_cons (a : Fin n → Tree n) (i : Fin n) (π : List (Fin n)) :
    (node a).fn (i :: π) = (a i).fn π := rfl

/-- Restrict a tree to the descendants of a path in its domain. -/
def subtree (t : Tree n) (π : List (Fin n)) : Option (Tree n) :=
  if h : (t.fn π).isSome then
    some {
      fn := fun ρ => t.fn (π ++ ρ)
      wf := by
        refine ⟨by simpa using Option.isSome_iff_ne_none.mp h, fun ρ i => ?_⟩
        simpa [List.append_assoc] using t.child_isSome_iff (π ++ ρ) i
    }
  else none

/-- The subtree at `π` exists if and only if `π` lies in the domain. -/
@[simp] theorem subtree_isSome_iff (t : Tree n) (π : List (Fin n)) :
    (t.subtree π).isSome ↔ (t.fn π).isSome := by
  unfold subtree
  split <;> simp_all

/-- A subtree reads the labels of its parent below the defining path. -/
theorem subtree_fn {t u : Tree n} {π : List (Fin n)} (h : t.subtree π = some u)
    (ρ : List (Fin n)) : u.fn ρ = t.fn (π ++ ρ) := by
  unfold subtree at h
  split at h
  · cases Option.some.inj h
    rfl
  · contradiction

/-- The subtree at the empty path is the tree itself. -/
@[simp] theorem subtree_nil (t : Tree n) : t.subtree [] = some t := by
  unfold subtree
  rw [dite_eq_left t.root_isSome]
  congr 1

/-- A tree whose root is not labeled `f` has no nonempty path in its domain. -/
theorem fn_cons_eq_none_of_root_ne_f (t : Tree n) (h : t.fn [] ≠ some Sym.f)
    (i : Fin n) (π : List (Fin n)) : t.fn (i :: π) = none := by
  by_contra hsome
  apply h
  apply (t.child_isSome_iff [] i).mp
  exact t.domain_append_left [i] π (Option.isSome_iff_ne_none.mpr hsome)

private theorem eq_leaf_of_root {t u : Tree n} {s : Sym} (hs : s ≠ Sym.f)
    (hu₀ : u.fn [] = some s) (hu_cons : ∀ i π, u.fn (i :: π) = none)
    (ht : t.fn [] = some s) : t = u := by
  ext1 π
  cases π with
  | nil => exact ht.trans hu₀.symm
  | cons i π =>
    rw [hu_cons]
    exact t.fn_cons_eq_none_of_root_ne_f (by simp [ht, hs]) i π

/-- A tree has root label `⊥` if and only if it is `⊥`. -/
@[simp] theorem root_eq_bot_iff (t : Tree n) : t.fn [] = some Sym.bot ↔ t = bot :=
  ⟨eq_leaf_of_root (by decide) rfl bot_fn_cons, fun h => h ▸ rfl⟩

/-- A tree has root label `⊤` if and only if it is `⊤`. -/
@[simp] theorem root_eq_top_iff (t : Tree n) : t.fn [] = some Sym.top ↔ t = top :=
  ⟨eq_leaf_of_root (by decide) rfl top_fn_cons, fun h => h ▸ rfl⟩

/-- The `i`-th child of a tree whose root is labeled `f`. -/
def branch (t : Tree n) (i : Fin n) (h : t.fn [] = some Sym.f) : Tree n where
  fn := fun π => t.fn (i :: π)
  wf := by
    refine ⟨Option.isSome_iff_ne_none.mp ((t.child_isSome_iff [] i).mpr h), fun π j => ?_⟩
    exact t.child_isSome_iff (i :: π) j

/-- Taking a child of a subtree appends its direction to the path. -/
theorem subtree_branch {t u : Tree n} {π : List (Fin n)} (h : t.subtree π = some u)
    (i : Fin n) (hf : u.fn [] = some Sym.f) :
    t.subtree (π ++ [i]) = some (u.branch i hf) := by
  have hπ : t.fn π = some Sym.f := by
    rw [← hf, subtree_fn h []]
    simp
  have hdom : (t.fn (π ++ [i])).isSome := (t.child_isSome_iff π i).mpr hπ
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((subtree_isSome_iff t _).mpr hdom)
  rw [hv]
  congr 1
  ext1 ρ
  rw [subtree_fn hv ρ]
  show t.fn (π ++ [i] ++ ρ) = u.fn (i :: ρ)
  rw [subtree_fn h]
  simp [List.append_assoc]

/-- A tree with root label `f` is the constructor node of its children. -/
theorem eq_node_of_root_eq_f (t : Tree n) (h : t.fn [] = some Sym.f) :
    t = node (fun i => t.branch i h) := by
  ext1 π
  cases π with
  | nil => exact h
  | cons i π => rfl

/-- Every tree is `⊥`, `⊤`, or a constructor node. -/
theorem eq_bot_or_eq_top_or_node (t : Tree n) :
    t = bot ∨ t = top ∨ ∃ a, t = node a := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp t.root_isSome
  cases s with
  | bot => exact Or.inl ((root_eq_bot_iff t).mp hs)
  | top => exact Or.inr (Or.inl ((root_eq_top_iff t).mp hs))
  | f => exact Or.inr (Or.inr ⟨_, t.eq_node_of_root_eq_f hs⟩)

/-- The constructor is injective. -/
@[simp] theorem node_eq_node_iff (a b : Fin n → Tree n) :
    node a = node b ↔ a = b := by
  constructor
  · intro h
    funext i
    ext1 π
    exact congrArg (fun t : Tree n => t.fn (i :: π)) h
  · rintro rfl
    rfl

private theorem ne_of_root_ne {t u : Tree n} (h : t.fn [] ≠ u.fn []) : t ≠ u :=
  fun htu => h (congrArg (fun x => x.fn []) htu)

/-- `⊥` and `⊤` are distinct trees. -/
@[simp] theorem bot_ne_top : (bot : Tree n) ≠ top :=
  ne_of_root_ne (by simp)

/-- A constructor node is not `⊥`. -/
@[simp] theorem node_ne_bot (a : Fin n → Tree n) : node a ≠ bot :=
  ne_of_root_ne (by simp)

/-- A constructor node is not `⊤`. -/
@[simp] theorem node_ne_top (a : Fin n → Tree n) : node a ≠ top :=
  ne_of_root_ne (by simp)

/-- `⊤` and `⊥` are distinct trees. -/
@[simp] theorem top_ne_bot : (top : Tree n) ≠ bot := bot_ne_top.symm

/-- `⊥` is not a constructor node. -/
@[simp] theorem bot_ne_node (a : Fin n → Tree n) : bot ≠ node a := (node_ne_bot a).symm

/-- `⊤` is not a constructor node. -/
@[simp] theorem top_ne_node (a : Fin n → Tree n) : top ≠ node a := (node_ne_top a).symm

/-- The covariant subtyping order compares labels at all shared paths. -/
def CovLe (t u : Tree n) : Prop :=
  ∀ π a b, t.fn π = some a → u.fn π = some b → a ≤ b

local instance : LE (Tree n) := ⟨Tree.CovLe⟩

private theorem covLe_refl (t : Tree n) : t ≤ t := by
  intro π a b ha hb
  exact (Option.some.inj (ha.symm.trans hb)).le

/-- A path in the domains of both endpoints of a chain `t ≤ u ≤ v` lies in the domain of `u`. -/
theorem middle_isSome {t u v : Tree n} (htu : t ≤ u) (huv : u ≤ v)
    (π : List (Fin n)) (ht : (t.fn π).isSome) (hv : (v.fn π).isSome) :
    (u.fn π).isSome := by
  induction π using List.reverseRecOn with
  | nil => exact u.root_isSome
  | append_singleton π i ih =>
    have ht' := (t.child_isSome_iff π i).mp ht
    have hv' := (v.child_isSome_iff π i).mp hv
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ih (by simp [ht']) (by simp [hv']))
    have hb' : b = Sym.f := le_antisymm (huv π b Sym.f hb hv') (htu π Sym.f b ht' hb)
    exact (u.child_isSome_iff π i).mpr (by simpa [hb'] using hb)

private theorem covLe_trans {t u v : Tree n} (htu : t ≤ u) (huv : u ≤ v) : t ≤ v := by
  intro π a c ha hc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (middle_isSome htu huv π (by simp [ha]) (by simp [hc]))
  exact le_trans (htu π a b ha hb) (huv π b c hb hc)

private theorem covLe_antisymm {t u : Tree n} (htu : t ≤ u) (hut : u ≤ t) : t = u := by
  have labels : ∀ π a b, t.fn π = some a → u.fn π = some b → a = b :=
    fun π a b ha hb => le_antisymm (htu π a b ha hb) (hut π b a hb ha)
  ext1 π
  induction π using List.reverseRecOn with
  | nil =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp t.root_isSome
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp u.root_isSome
    rw [ha, hb, labels [] a b ha hb]
  | append_singleton π i ih =>
    have hd : (t.fn (π ++ [i])).isSome ↔ (u.fn (π ++ [i])).isSome := by
      rw [child_isSome_iff, child_isSome_iff, ih]
    cases ht : t.fn (π ++ [i]) <;> cases hu : u.fn (π ++ [i])
    · rfl
    · simp [ht, hu] at hd
    · simp [ht, hu] at hd
    · exact congrArg some (labels _ _ _ ht hu)

/-- Trees are partially ordered by the covariant subtyping order. -/
instance : PartialOrder (Tree n) where
  le := Tree.CovLe
  le_refl := covLe_refl
  le_trans := fun _ _ _ => covLe_trans
  le_antisymm := fun _ _ => covLe_antisymm

/-- `⊥` is the least tree. -/
@[simp] theorem bot_le (t : Tree n) : bot ≤ t := by
  intro π a b ha hb
  cases π with
  | nil =>
    simp only [bot_fn_nil, Option.some.injEq] at ha
    subst a
    exact Sym.bot_le b
  | cons i π => simp at ha

/-- `⊤` is the greatest tree. -/
@[simp] theorem le_top (t : Tree n) : t ≤ top := by
  intro π a b ha hb
  cases π with
  | nil =>
    simp only [top_fn_nil, Option.some.injEq] at hb
    subst b
    exact Sym.le_top a
  | cons i π => simp at hb

/-- Only `⊥` lies below `⊥`. -/
@[simp] theorem le_bot_iff (t : Tree n) : t ≤ bot ↔ t = bot :=
  ⟨fun h => le_antisymm h (bot_le t), fun h => h ▸ le_rfl⟩

/-- Only `⊤` lies above `⊤`. -/
@[simp] theorem top_le_iff (t : Tree n) : top ≤ t ↔ t = top :=
  ⟨fun h => le_antisymm (le_top t) h, fun h => h ▸ le_rfl⟩

/-- Constructor nodes compare childwise in the covariant order. -/
@[simp] theorem node_le_node_iff (a b : Fin n → Tree n) :
    node a ≤ node b ↔ ∀ i, a i ≤ b i := by
  constructor
  · intro h i π x y hx hy
    exact h (i :: π) x y hx hy
  · intro h π x y hx hy
    cases π with
    | nil => exact (Option.some.inj (hx.symm.trans hy)).le
    | cons i π => exact h i π x y hx hy

/-- Root-case characterization of the covariant order: `t = ⊥`, `u = ⊤`, or both are
constructor nodes with childwise related children. -/
theorem le_iff_root_cases (t u : Tree n) :
    t ≤ u ↔ t = bot ∨ u = top ∨
      ∃ a b, t = node a ∧ u = node b ∧ ∀ i, a i ≤ b i := by
  constructor
  · intro h
    rcases t.eq_bot_or_eq_top_or_node with ht | rfl | ⟨a, rfl⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl ((top_le_iff u).mp h))
    · rcases u.eq_bot_or_eq_top_or_node with rfl | hu | ⟨b, rfl⟩
      · exact False.elim (node_ne_bot a ((le_bot_iff _).mp h))
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr ⟨a, b, rfl, rfl, (node_le_node_iff ..).mp h⟩)
  · rintro (rfl | rfl | ⟨a, b, rfl, rfl, h⟩)
    · exact bot_le u
    · exact le_top t
    · exact (node_le_node_iff ..).mpr h

end Tree

end DeciENSSE
