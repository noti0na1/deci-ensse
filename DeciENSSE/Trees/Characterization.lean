import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.FixedPoints
import DeciENSSE.Trees.Finite
import DeciENSSE.Trees.Order
import DeciENSSE.Trees.Regular

/-! # Semantic characterizations

The variance-parameterized subtyping order is the greatest fixed point of the monotone operator
`Step c` capturing the three root cases (`t = ⊥`, `u = ⊤`, or both constructor nodes with
oriented child comparisons) (`treeLe_eq_gfp`). Finite trees (`FTree n`) represent precisely the
trees with a finite domain (`toTree_range_iff`), and finite graphs (`RGraph n`) unfold to
precisely the regular trees, i.e., trees with finitely many distinct subtrees
(`unfold_range_iff`).

## Main declarations

- `Step`, `stepHom`, `le_of_postfixed`, `treeLe_eq_gfp`: coinductive characterization of
  `Tree.Le c`.
- `domain`, `exists_ftree_of_bounded`, `toTree_range_iff`: characterization of finite trees.
- `subtrees`, `graphOf`, `unfold_range_iff`: characterization of regular trees.
- `domain_normalize`, `finite_domain_normalize_iff`, `finite_subtrees_normalize_iff`:
  normalization preserves domains, finiteness, and regularity.
-/

namespace DeciENSSE.Characterization

open Tree

variable {n : ℕ}

/-- One step of the coinductive subtyping operator: `t = ⊥`, `u = ⊤`, or `t = f(a)` and
`u = f(b)` with `R` relating each child pair in the direction selected by `c`. -/
def Step (c : Fin n → Bool) (R : Tree n → Tree n → Prop) (t u : Tree n) : Prop :=
  t = bot ∨ u = top ∨ ∃ a b, t = node a ∧ u = node b ∧
    ∀ i, if c i then R (b i) (a i) else R (a i) (b i)

/-- `Step c` packaged as an order homomorphism on binary relations. -/
def stepHom (c : Fin n → Bool) :
    (Tree n → Tree n → Prop) →o (Tree n → Tree n → Prop) where
  toFun := Step c
  monotone' := by
    intro R S hRS t u h
    rcases h with h1 | h1 | ⟨a, b, rfl, rfl, hab⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨a, b, rfl, rfl, fun i => ?_⟩)
      have hi := hab i
      cases hc : c i <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at hi ⊢ <;>
        exact hRS _ _ hi

/-- Coinduction: every post-fixed point of `Step c` is contained in `Tree.Le c`. -/
theorem le_of_postfixed (c : Fin n → Bool) (R : Tree n → Tree n → Prop)
    (hR : ∀ t u, R t u → Step c R t u) : ∀ t u, R t u → Tree.Le c t u := by
  intro t u h π
  induction π generalizing t u with
  | nil =>
    intro a b ha hb
    simp only [polarity_nil, Sym.LeP, Bool.false_eq_true, ite_false]
    rcases hR t u h with rfl | rfl | ⟨A, B, rfl, rfl, _⟩
    · simp only [bot_fn_nil, Option.some.injEq] at ha
      subst ha
      exact Sym.bot_le b
    · simp only [top_fn_nil, Option.some.injEq] at hb
      subst hb
      exact Sym.le_top a
    · simp only [node_fn_nil, Option.some.injEq] at ha hb
      subst ha
      subst hb
      exact le_rfl
  | cons i π ih =>
    intro a b ha hb
    rcases hR t u h with rfl | rfl | ⟨A, B, rfl, rfl, hAB⟩
    · simp at ha
    · simp at hb
    · simp only [node_fn_cons] at ha hb
      have hi := hAB i
      simp only [polarity_cons, Sym.LeP]
      by_cases hc : c i = true
      · simp only [hc, ite_true] at hi
        have hih := ih (B i) (A i) hi b a hb ha
        by_cases hp : polarity c π = true <;> simpa [hc, hp, Sym.LeP] using hih
      · simp only [hc] at hi
        simpa [Bool.eq_false_iff.mpr hc, Sym.LeP] using ih (A i) (B i) hi a b ha hb

/-- `Tree.Le c` is a post-fixed point of `stepHom c`. -/
theorem treeLe_postfixed (c : Fin n → Bool) : Tree.Le c ≤ stepHom c (Tree.Le c) :=
  fun t u h => (treeLe_iff_root_cases c t u).mp h

/-- `Tree.Le c` is the greatest fixed point of `stepHom c`. -/
theorem treeLe_eq_gfp (c : Fin n → Bool) : Tree.Le c = OrderHom.gfp (stepHom c) :=
  le_antisymm (OrderHom.le_gfp _ (treeLe_postfixed c))
    (OrderHom.gfp_le _ (le_of_postfixed c))

/-- The set of paths labeled by `t`. -/
def domain (t : Tree n) : Set (List (Fin n)) :=
  {π | (t.fn π).isSome}

/-- Every inductive finite tree has a finite path domain. -/
theorem domain_toTree_finite (s : FTree n) : (domain s.toTree).Finite := by
  induction s with
  | bot =>
    apply (Set.finite_singleton ([] : List (Fin n))).subset
    intro π h
    cases π with
    | nil => rfl
    | cons i π => simp [domain] at h
  | top =>
    apply (Set.finite_singleton ([] : List (Fin n))).subset
    intro π h
    cases π with
    | nil => rfl
    | cons i π => simp [domain] at h
  | node a ih =>
    apply ((Set.finite_singleton ([] : List (Fin n))).union
      (Set.finite_iUnion (fun i => (ih i).image (List.cons i)))).subset
    intro π h
    cases π with
    | nil => exact Or.inl rfl
    | cons i π =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, π, ?_, rfl⟩)
      simpa [domain] using h

/-- A tree whose domain has bounded path length is represented by an inductive finite tree. -/
theorem exists_ftree_of_bounded :
    ∀ (N : ℕ) (t : Tree n), (∀ π, (t.fn π).isSome → π.length < N) →
      ∃ s : FTree n, s.toTree = t := by
  intro N
  induction N with
  | zero =>
    intro t h
    exact absurd (h [] t.root_isSome) (by simp)
  | succ N ih =>
    intro t h
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · exact ⟨.bot, rfl⟩
    · exact ⟨.top, rfl⟩
    · have hc : ∀ i, ∃ s : FTree n, s.toTree = a i := by
        intro i
        apply ih (a i)
        intro π hπ
        have hlen := h (i :: π) (by simpa using hπ)
        simp at hlen
        omega
      choose s hs using hc
      exact ⟨.node s, by simp [hs]⟩

/-- A tree is represented by an `FTree n` if and only if its domain is finite. -/
theorem toTree_range_iff (t : Tree n) :
    (∃ s : FTree n, s.toTree = t) ↔ (domain t).Finite := by
  constructor
  · rintro ⟨s, rfl⟩
    exact domain_toTree_finite s
  · intro hfin
    obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
    apply exists_ftree_of_bounded (B + 1) t
    intro π hπ
    have hle : π.length ≤ B := hB ⟨π, hπ, rfl⟩
    omega

/-- The set of all subtrees of `t`. -/
def subtrees (t : Tree n) : Set (Tree n) :=
  {u | ∃ π, t.subtree π = some u}

/-- Every subtree of a graph unfolding is the unfolding of a rerooting of the graph. -/
theorem subtree_unfold (g : RGraph n) {π : List (Fin n)} {u : Tree n}
    (h : g.unfold.subtree π = some u) : ∃ p, u = (g.reroot p).unfold := by
  have hdom : (g.unfold.fn π).isSome := (subtree_isSome_iff _ _).mp (by simp [h])
  obtain ⟨p, hp⟩ : ∃ p, g.walk π = some p := by
    rw [RGraph.unfold_fn] at hdom
    exact Option.isSome_iff_exists.mp (by simpa using hdom)
  refine ⟨p, ?_⟩
  ext1 ρ
  rw [subtree_fn h ρ, RGraph.unfold_fn, RGraph.unfold_fn, RGraph.walk, RGraph.walk,
    RGraph.walkFrom_append, RGraph.reroot_root, RGraph.walkFrom_reroot, RGraph.reroot_label]
  change ((g.walk π).bind _).map _ = _
  rw [hp]
  rfl

/-- Every finite graph unfolds to a tree with finitely many distinct subtrees. -/
theorem unfold_regular (g : RGraph n) : (subtrees g.unfold).Finite := by
  apply (Set.finite_range (fun p : Fin g.size => (g.reroot p).unfold)).subset
  rintro u ⟨π, h⟩
  obtain ⟨p, hp⟩ := subtree_unfold g h
  exact ⟨p, hp.symm⟩

section Construction

variable (t : Tree n) (hS : (subtrees t).Finite)

/-- Every subtree of `t` belongs to the finite set `hS.toFinset`. -/
theorem mem_toFinset_of_subtree {π : List (Fin n)} {u : Tree n}
    (h : t.subtree π = some u) : u ∈ hS.toFinset :=
  hS.mem_toFinset.mpr ⟨π, h⟩

/-- Every child of a constructor subtree remains in `hS.toFinset`. -/
theorem branch_mem (u : hS.toFinset) (i : Fin n) (hf : u.val.fn [] = some Sym.f) :
    u.val.branch i hf ∈ hS.toFinset := by
  obtain ⟨π, hπ⟩ := hS.mem_toFinset.mp u.property
  exact mem_toFinset_of_subtree t hS (Tree.subtree_branch hπ i hf)

/-- The finite rooted graph whose states are the distinct subtrees of `t`. -/
noncomputable def graphOf : RGraph n where
  size := hS.toFinset.card
  root := hS.toFinset.equivFin ⟨t, mem_toFinset_of_subtree t hS (Tree.subtree_nil t)⟩
  label := fun p => (hS.toFinset.equivFin.symm p).val.rootLabel
  child := fun p i =>
    if hf : (hS.toFinset.equivFin.symm p).val.fn [] = some Sym.f then
      hS.toFinset.equivFin ⟨_, branch_mem t hS _ i hf⟩
    else p

/-- Walking `graphOf t hS` from any state reads the labels of the corresponding subtree. -/
theorem graphOf_walkFrom (ρ : List (Fin n)) (p : Fin (graphOf t hS).size) :
    ((graphOf t hS).walkFrom p ρ).map (graphOf t hS).label =
      (hS.toFinset.equivFin.symm p).val.fn ρ := by
  induction ρ generalizing p with
  | nil => exact (Tree.fn_nil_eq_rootLabel _).symm
  | cons i ρ ih =>
    have hlab : (graphOf t hS).label p = (hS.toFinset.equivFin.symm p).val.rootLabel := rfl
    by_cases hf : (hS.toFinset.equivFin.symm p).val.fn [] = some Sym.f
    · have hl : (graphOf t hS).label p = Sym.f := by
        rw [hlab]
        have hfn := Tree.fn_nil_eq_rootLabel (hS.toFinset.equivFin.symm p).val
        rw [hf] at hfn
        exact (Option.some.inj hfn).symm
      have hc : (graphOf t hS).child p i =
          hS.toFinset.equivFin ⟨_, branch_mem t hS _ i hf⟩ := by
        simp only [graphOf]
        exact dite_eq_left hf
      rw [RGraph.walkFrom, ite_eq_left hl, ih, hc, Equiv.symm_apply_apply]
      rfl
    · have hl : (graphOf t hS).label p ≠ Sym.f := by
        rw [hlab]
        intro h'
        apply hf
        rw [Tree.fn_nil_eq_rootLabel, h']
      rw [RGraph.walkFrom, ite_eq_right hl]
      exact (fn_cons_eq_none_of_root_ne_f _ hf i ρ).symm

/-- `graphOf t hS` unfolds back to `t`. -/
theorem graphOf_unfold : (graphOf t hS).unfold = t := by
  ext1 ρ
  rw [RGraph.unfold_fn, RGraph.walk, graphOf_walkFrom]
  simp [graphOf]

end Construction

/-- A tree is the unfolding of some finite graph `RGraph n` if and only if it has finitely many
distinct subtrees (i.e., it is regular). -/
theorem unfold_range_iff (t : Tree n) :
    (∃ g : RGraph n, g.unfold = t) ↔ (subtrees t).Finite := by
  constructor
  · rintro ⟨g, rfl⟩
    exact unfold_regular g
  · intro hS
    exact ⟨graphOf t hS, graphOf_unfold t hS⟩

/-- Every finite tree is regular. -/
theorem subtrees_finite_of_domain_finite (t : Tree n) (h : (domain t).Finite) :
    (subtrees t).Finite := by
  apply (h.image (fun π => (t.subtree π).getD t)).subset
  rintro u ⟨π, hπ⟩
  refine ⟨π, ?_, by simp [hπ]⟩
  show (t.fn π).isSome
  exact (subtree_isSome_iff t π).mp (by simp [hπ])

/-! ## Normalization preserves the tree classes -/

/-- Normalization preserves the path domain. -/
@[simp] theorem domain_normalize (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    domain (Tree.normalize c p t) = domain t := by
  ext π
  simp [domain]

/-- Normalization preserves finiteness. -/
theorem finite_domain_normalize_iff (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    (domain (Tree.normalize c p t)).Finite ↔ (domain t).Finite := by
  rw [domain_normalize]

/-- Every subtree of a normalization of `t` is one of the two normalizations of a subtree of
`t`. -/
theorem subtrees_normalize_subset (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    subtrees (Tree.normalize c p t) ⊆
      Tree.normalize c false '' subtrees t ∪ Tree.normalize c true '' subtrees t := by
  rintro u ⟨π, hπ⟩
  rw [subtree_normalize] at hπ
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hπ
  cases hb : Bool.xor p (polarity c π) with
  | false => exact Or.inl ⟨v, ⟨π, hv⟩, rfl⟩
  | true => exact Or.inr ⟨v, ⟨π, hv⟩, rfl⟩

/-- Normalization preserves regularity (having finitely many distinct subtrees). -/
theorem finite_subtrees_normalize_iff (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    (subtrees (Tree.normalize c p t)).Finite ↔ (subtrees t).Finite := by
  have h : ∀ t : Tree n, (subtrees t).Finite → (subtrees (Tree.normalize c p t)).Finite :=
    fun t ht => ((ht.image _).union (ht.image _)).subset (subtrees_normalize_subset c p t)
  refine ⟨fun ht => ?_, h t⟩
  simpa using h _ ht

end DeciENSSE.Characterization
