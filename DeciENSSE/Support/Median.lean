import Mathlib.Data.Set.Finite.List
import DeciENSSE.Trees.Characterization
import DeciENSSE.Trees.Safety

/-! # Tree medians and finite realization

Extending each tree by freezing leaf labels (`leafExt`) embeds the covariant tree order into the
pointwise order on total label maps `List (Fin n) → Sym`. Pruning the pointwise median of three
trees yields a tree (`treeMedian`) that preserves constructors and commutes with leaf duality.
Beyond the maximum depth of three finite trees, all three extensions carry extreme labels (`⊥`
or `⊤`) only, so their median is again finite (`finite_treeMedian`).

## Main declarations

- `leafExt`, `le_iff_leafExt`, `leafExt_injective`: constant leaf extension of a tree.
- `medianSym`: median in the three-element chain `⊥ < f < ⊤`.
- `Active`, `prune`, `leafExt_prune`: pruning a total labeling at its first leaf along each path.
- `treeMedian`, `treeMedian_mono`, `treeMedian_node`, `dual_treeMedian`: the tree median.
- `finite_treeMedian`, `exists_ftree_treeMedian`: the median of finite trees is finite.
-/

namespace DeciENSSE.Support.Median

variable {n : ℕ}

/-! ## Constant leaf extension -/

/-- Constant leaf extension of `t`: the label at `w` when `w` lies in the domain of `t`, or the
leaf label (`⊥` or `⊤`) encountered upon leaving the domain. -/
def leafExt (t : Tree n) (w : List (Fin n)) : Sym :=
  (Safety.trace t w).rootLabel

/-- The constant leaf extension of `⊥` is `⊥` at every path. -/
@[simp] theorem leafExt_bot (w : List (Fin n)) : leafExt Tree.bot w = .bot := by
  simp [leafExt, Tree.rootLabel]

/-- The constant leaf extension of `⊤` is `⊤` at every path. -/
@[simp] theorem leafExt_top (w : List (Fin n)) : leafExt Tree.top w = .top := by
  simp [leafExt, Tree.rootLabel]

/-- A constructor node has label `f` at the empty path. -/
@[simp] theorem leafExt_node_nil (a : Fin n → Tree n) : leafExt (Tree.node a) [] = .f := rfl

/-- The constant leaf extension of a constructor node descends to the selected child. -/
@[simp] theorem leafExt_node_cons (a : Fin n → Tree n) (i : Fin n) (w : List (Fin n)) :
    leafExt (Tree.node a) (i :: w) = leafExt (a i) w := by
  simp [leafExt]

/-- At any path in the domain of `t`, `leafExt t` agrees with `t.fn`. -/
theorem leafExt_of_fn {t : Tree n} {w : List (Fin n)} {s : Sym}
    (h : t.fn w = some s) : leafExt t w = s := by
  induction w generalizing t with
  | nil => simp [leafExt, Tree.rootLabel, h]
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp at h
    · simp at h
    · rw [leafExt_node_cons]
      exact ih (by simpa using h)

/-- `leafExt t w = .f` if and only if `w` is a constructor position of `t`. -/
theorem leafExt_eq_f_iff (t : Tree n) (w : List (Fin n)) :
    leafExt t w = .f ↔ t.fn w = some .f := by
  refine ⟨fun h => ?_, leafExt_of_fn⟩
  induction w generalizing t with
  | nil =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩ <;> simp_all
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp at h
    · simp at h
    · simpa using ih (a i) (by simpa using h)

/-- One extension step reads the next tree label if present, or retains the preceding leaf
label. -/
theorem leafExt_step (t : Tree n) (w : List (Fin n)) (i : Fin n) :
    leafExt t (w ++ [i]) = (t.fn (w ++ [i])).getD (leafExt t w) := by
  induction w generalizing t with
  | nil =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · simp [leafExt, Tree.rootLabel]
      rw [Tree.fn_nil_eq_rootLabel (a i)]
      rfl
  | cons j w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · simpa using ih (t := a j)

/-- `w` has a `⊤`-labeled prefix in `t` if and only if `leafExt t w = .top`. -/
@[simp] theorem covPrefTop_iff_leafExt (w : List (Fin n)) (t : Tree n) :
    CovPrefTop w t ↔ leafExt t w = .top := by
  change Safety.HasLabel t w .top ↔ _
  rw [← Safety.trace_eq_top_iff]
  rcases (Safety.trace t w).eq_bot_or_eq_top_or_node with h | h | ⟨a, h⟩ <;>
    simp [leafExt, Tree.rootLabel, h]

/-- `w` has a `⊥`-labeled prefix in `t` if and only if `leafExt t w = .bot`. -/
@[simp] theorem covPrefBot_iff_leafExt (w : List (Fin n)) (t : Tree n) :
    CovPrefBot w t ↔ leafExt t w = .bot := by
  change Safety.HasLabel t w .bot ↔ _
  rw [← Safety.trace_eq_bot_iff]
  rcases (Safety.trace t w).eq_bot_or_eq_top_or_node with h | h | ⟨a, h⟩ <;>
    simp [leafExt, Tree.rootLabel, h]

/-- The covariant order coincides with the pointwise order on constant leaf extensions. -/
theorem le_iff_leafExt (t u : Tree n) : t ≤ u ↔ ∀ w, leafExt t w ≤ leafExt u w := by
  rw [cov_le_iff_safe]
  simp only [covPrefTop_iff_leafExt, covPrefBot_iff_leafExt]
  have hs (a b : Sym) : ((a = .top → b = .top) ∧ (b = .bot → a = .bot)) ↔ a ≤ b := by
    cases a <;> cases b <;> decide
  simp only [hs]

/-- A tree is uniquely determined by its constant leaf extension. -/
theorem leafExt_injective : Function.Injective (@leafExt n) := by
  intro a b h
  apply le_antisymm <;> apply (le_iff_leafExt _ _).mpr <;> intro w <;> rw [h]

/-- Once `leafExt t` reaches an extreme label (`⊥` or `⊤`), it remains constant on all
descendants. -/
theorem leafExt_absorb (t : Tree n) (w v : List (Fin n)) (h : leafExt t w ≠ .f) :
    leafExt t (w ++ v) = leafExt t w := by
  rcases (Safety.trace t w).eq_bot_or_eq_top_or_node with ht | ht | ⟨a, ht⟩
  · simp [leafExt, Safety.trace_append, ht]
  · simp [leafExt, Safety.trace_append, ht]
  · simp [leafExt, Tree.rootLabel, ht] at h

/-- Constant leaf extension commutes with leaf duality. -/
@[simp] theorem leafExt_dual (t : Tree n) (w : List (Fin n)) :
    leafExt (Tree.dual t) w = Sym.flip true (leafExt t w) := by
  induction w generalizing t with
  | nil =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩ <;> simp [Sym.flip]
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp [Sym.flip]
    · simp [Sym.flip]
    · simp [ih]

/-! ## The median in `⊥ < f < ⊤` -/

/-- The median of three elements in the linear order `⊥ < f < ⊤`. -/
def medianSym (a b c : Sym) : Sym :=
  max (min a b) (min (max a b) c)

/-- The label median is monotone in all three arguments. -/
theorem medianSym_mono {a a' b b' c c' : Sym}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    medianSym a b c ≤ medianSym a' b' c' :=
  max_le_max (min_le_min ha hb) (min_le_min (max_le_max ha hb) hc)

/-- Two equal inputs determine the median. -/
@[simp] theorem medianSym_self (a c : Sym) : medianSym a a c = a := by
  cases a <;> cases c <;> decide

/-- Swapping the first two arguments preserves the median. -/
theorem medianSym_swap (a b c : Sym) : medianSym a b c = medianSym b a c := by
  simp [medianSym, min_comm, max_comm]

/-- Flipping all three labels flips their median. -/
theorem medianSym_flip (a b c : Sym) :
    Sym.flip true (medianSym a b c) =
      medianSym (Sym.flip true a) (Sym.flip true b) (Sym.flip true c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- An extreme median requires two equal extreme inputs, so absorption is preserved. -/
theorem medianSym_absorb (a b c a' b' c' : Sym)
    (ha : a ≠ .f → a' = a) (hb : b ≠ .f → b' = b) (hc : c ≠ .f → c' = c)
    (h : medianSym a b c ≠ .f) : medianSym a' b' c' = medianSym a b c := by
  cases a <;> cases b <;> cases c <;> simp_all [medianSym]

/-- A constructor median requires at least one constructor input. -/
theorem medianSym_eq_f {a b c : Sym} (h : medianSym a b c = .f) :
    a = .f ∨ b = .f ∨ c = .f := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-! ## Pruning an absorbing label map -/

/-- A path survives pruning when all of its proper prefixes carry label `f`. -/
def Active (labels : List (Fin n) → Sym) (π : List (Fin n)) : Prop :=
  ∀ τ, τ <+: π → τ ≠ π → labels τ = .f

/-- The empty path always survives pruning. -/
@[simp] theorem active_nil (labels : List (Fin n) → Sym) : Active labels [] :=
  fun _ hp hn => False.elim (hn (List.prefix_nil.mp hp))

/-- A path `π ++ [i]` survives pruning if and only if `π` survives and carries label `f`. -/
theorem active_append_singleton (labels : List (Fin n) → Sym)
    (π : List (Fin n)) (i : Fin n) :
    Active labels (π ++ [i]) ↔ Active labels π ∧ labels π = .f := by
  constructor
  · intro h
    have hne : π ≠ π ++ [i] := by
      intro he
      have hlen := congrArg List.length he
      simp at hlen
    refine ⟨?_, h π (List.prefix_append _ _) hne⟩
    intro τ hp hn
    apply h τ (hp.trans (List.prefix_append _ _))
    intro he
    have hle := hp.length_le
    simp [he] at hle
    omega
  · rintro ⟨h, hf⟩ τ hp hn
    have hlen : τ.length ≤ π.length := by
      have hle := hp.length_le
      have hneq : τ.length ≠ (π ++ [i]).length := fun he => hn (hp.eq_of_length he)
      simp only [List.length_append, List.length_singleton] at hle hneq
      omega
    have hprefix : τ <+: π :=
      List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hlen
    by_cases he : τ = π
    · simpa [he] using hf
    · exact h τ hprefix he

/-- Prune a total label map into a tree by cutting below the first extreme label on each path. -/
noncomputable def prune (labels : List (Fin n) → Sym) : Tree n := by
  classical
  exact {
    fn := fun w => if Active labels w then some (labels w) else none
    wf := by
      refine ⟨by simp, fun w i => ?_⟩
      simp only [active_append_singleton]
      by_cases h : Active labels w <;> simp [h]
  }

open Classical in
/-- `prune labels` retains `labels w` at every surviving path `w` and is `none` elsewhere. -/
theorem prune_fn (labels : List (Fin n) → Sym) (w : List (Fin n)) :
    (prune labels).fn w = if Active labels w then some (labels w) else none := by
  simp only [prune]

/-- Pruning is a right inverse of `leafExt` on absorbing label maps. -/
theorem leafExt_prune (labels : List (Fin n) → Sym)
    (h : ∀ w v, labels w ≠ .f → labels (w ++ v) = labels w) :
    leafExt (prune labels) = labels := by
  classical
  funext w
  induction w using List.reverseRecOn with
  | nil => simp [leafExt, Tree.rootLabel, prune]
  | append_singleton w i ih =>
    rw [leafExt_step, ih]
    by_cases ha : Active labels (w ++ [i])
    · simp [prune, ha]
    · simp only [prune, ite_eq_right ha, Option.getD_none]
      by_cases hw : labels w = .f
      · have hnot : ¬ Active labels w := fun haw => ha ((active_append_singleton ..).mpr ⟨haw, hw⟩)
        obtain ⟨v, hp, _, hv⟩ := by
          simpa only [Active, not_forall, Classical.not_imp] using hnot
        obtain ⟨s, rfl⟩ := hp
        exact False.elim (hv ((h v s hv).symm.trans hw))
      · exact (h w [i] hw).symm

/-! ## The median tree -/

/-- Pointwise median of three trees, obtained by pruning the pointwise median of their constant
leaf extensions. -/
noncomputable def treeMedian (a b c : Tree n) : Tree n :=
  prune (fun w => medianSym (leafExt a w) (leafExt b w) (leafExt c w))

/-- Constant leaf extension of `treeMedian` is the pointwise median of the three extensions. -/
@[simp] theorem leafExt_treeMedian (a b c : Tree n) (w : List (Fin n)) :
    leafExt (treeMedian a b c) w = medianSym (leafExt a w) (leafExt b w) (leafExt c w) := by
  apply congrFun (leafExt_prune _ _) w
  intro v s h
  exact medianSym_absorb _ _ _ _ _ _ (leafExt_absorb a v s) (leafExt_absorb b v s)
    (leafExt_absorb c v s) h

/-- The tree median is monotone in all three arguments. -/
theorem treeMedian_mono {a a' b b' c c' : Tree n}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    treeMedian a b c ≤ treeMedian a' b' c' := by
  apply (le_iff_leafExt _ _).mpr
  intro w
  simp only [leafExt_treeMedian]
  exact medianSym_mono ((le_iff_leafExt _ _).mp ha w) ((le_iff_leafExt _ _).mp hb w)
    ((le_iff_leafExt _ _).mp hc w)

/-- Two equal trees determine the median. -/
@[simp] theorem treeMedian_self (a c : Tree n) : treeMedian a a c = a := by
  apply leafExt_injective
  funext w
  simp

/-- Swapping the first two arguments preserves the tree median. -/
theorem treeMedian_swap (a b c : Tree n) : treeMedian a b c = treeMedian b a c := by
  apply leafExt_injective
  funext w
  simp [medianSym_swap]

/-- The tree median commutes with the constructor childwise. -/
theorem treeMedian_node (a b c : Fin n → Tree n) :
    treeMedian (Tree.node a) (Tree.node b) (Tree.node c) =
      Tree.node (fun i => treeMedian (a i) (b i) (c i)) := by
  apply leafExt_injective
  funext w
  cases w <;> simp

/-- Leaf duality commutes with the tree median. -/
theorem dual_treeMedian (a b c : Tree n) :
    Tree.dual (treeMedian a b c) =
      treeMedian (Tree.dual a) (Tree.dual b) (Tree.dual c) := by
  apply leafExt_injective
  funext w
  simp [medianSym_flip]

/-- The median of three finite trees is finite: beyond the maximum path length `h` of the three
trees, all three constant leaf extensions take extreme labels only, so the median has no
constructor at length `h + 1` and its domain has path length at most `h + 1`. -/
theorem finite_treeMedian {a b c : Tree n}
    (ha : (Characterization.domain a).Finite) (hb : (Characterization.domain b).Finite)
    (hc : (Characterization.domain c).Finite) :
    (Characterization.domain (treeMedian a b c)).Finite := by
  obtain ⟨h, hh⟩ := ((ha.union (hb.union hc)).image List.length).bddAbove
  have hdeep : ∀ t : Tree n,
      Characterization.domain t ⊆
        Characterization.domain a ∪ (Characterization.domain b ∪ Characterization.domain c) →
      ∀ w : List (Fin n), h < w.length → leafExt t w ≠ .f := by
    intro t ht w hw hf
    have hmem : w ∈ Characterization.domain t := by
      simp [Characterization.domain, (leafExt_eq_f_iff t w).mp hf]
    have hle := hh ⟨w, ht hmem, rfl⟩
    omega
  apply (List.finite_length_le (Fin n) (h + 1)).subset
  intro π hπ
  show π.length ≤ h + 1
  by_contra hlen
  have hne : π.take (h + 1) ≠ π := fun he => by
    have htake := congrArg List.length he
    simp at htake
    omega
  have hf := (leafExt_eq_f_iff _ _).mpr
    ((treeMedian a b c).label_eq_f_of_proper_prefix (List.take_prefix _ _) hne hπ)
  rw [leafExt_treeMedian] at hf
  have hlt : h < (π.take (h + 1)).length := by
    simp
    omega
  rcases medianSym_eq_f hf with hf | hf | hf
  · exact hdeep a (fun _ hw => Or.inl hw) _ hlt hf
  · exact hdeep b (fun _ hw => Or.inr (Or.inl hw)) _ hlt hf
  · exact hdeep c (fun _ hw => Or.inr (Or.inr hw)) _ hlt hf

/-- The median of three inductive finite trees is represented by an inductive finite tree. -/
theorem exists_ftree_treeMedian (a b c : FTree n) :
    ∃ m : FTree n, m.toTree = treeMedian a.toTree b.toTree c.toTree :=
  (Characterization.toTree_range_iff _).mpr
    (finite_treeMedian (Characterization.domain_toTree_finite a)
      (Characterization.domain_toTree_finite b) (Characterization.domain_toTree_finite c))

end DeciENSSE.Support.Median
