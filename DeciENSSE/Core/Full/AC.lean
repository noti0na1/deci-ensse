import DeciENSSE.Core.Basic
import DeciENSSE.Trees.Safety

/-! # Path cones of a covariant tree

A covariant tree `t` is described by two sets of paths: its *top cone* (`topCone`), consisting of
all paths with a `⊤`-labeled prefix, and its *non-bottom cone* (`nonBotCone`), consisting of all
paths with no `⊥`-labeled prefix (note that `nonBotCone` includes paths below `⊤` leaves, not
only constructor positions).

Both `nonBotCone t` and the complement of `topCone t` are prefix-closed sets whose union covers
all words. Conversely, every covering pair of prefix-closed sets is realized by a unique tree
(`Pair`, `realize`, `realize_observations`). The covariant order is equivalent to inclusion of
non-bottom cones together with reverse inclusion of the non-bottom cones of the duals
(`order_iff`).

## Main declarations

- `topCone`, `nonBotCone`: the top and non-bottom path cones of a tree.
- `nonBotCone_node`, `nonBotCone_dual`, `topCone_dual`, `order_iff`: behavior under constructors,
  duality, and the covariant order.
- `Pair`, `realize`, `realize_observations`: realizing a covering pair of prefix-closed sets as
  a tree.
-/

namespace DeciENSSE.Core.Full.AC

variable {n : ℕ}

/-- The top cone of `t`: paths having a prefix labeled `⊤`. -/
def topCone (t : Tree n) (w : List (Fin n)) : Prop :=
  Safety.HasLabel t w Sym.top

/-- The non-bottom cone of `t`: prefix-closed set of paths having no prefix labeled `⊥`. -/
def nonBotCone (t : Tree n) : Descriptive.tree (Fin n) where
  val := {w | ¬ Safety.HasLabel t w Sym.bot}
  property := by
    rintro u a h ⟨p, hpu, hp⟩
    exact h ⟨p, hpu.trans (List.prefix_append u [a]), hp⟩

/-- A path lies in `nonBotCone t` if and only if none of its prefixes is labeled `⊥`. -/
@[simp] theorem nonBotCone_mem (t : Tree n) (w : List (Fin n)) :
    w ∈ nonBotCone t ↔ ¬ Safety.HasLabel t w Sym.bot := Iff.rfl

/-- The top cone of `⊥` is empty. -/
@[simp] theorem topCone_bot (w : List (Fin n)) : ¬ topCone Tree.bot w := by
  simp [topCone]

/-- The top cone of `⊤` contains every path. -/
@[simp] theorem topCone_top (w : List (Fin n)) : topCone Tree.top w := by
  simp [topCone]

/-- The non-bottom cone of `⊥` is empty. -/
@[simp] theorem nonBotCone_bot : nonBotCone (Tree.bot : Tree n) = ⊥ := by
  ext w
  simp

/-- The non-bottom cone of `⊤` contains every path. -/
@[simp] theorem nonBotCone_top : nonBotCone (Tree.top : Tree n) = ⊤ := by
  ext w
  simp

/-- The non-bottom cone of a constructor node combines those of its children. -/
@[simp] theorem nonBotCone_node (a : Fin n → Tree n) :
    nonBotCone (Tree.node a) = PrefixSet.node (nonBotCone ∘ a) := by
  ext w
  cases w with
  | nil => simp [Safety.HasLabel]
  | cons i w => simp [Safety.hasLabel_node_cons _ _ _ Sym.bot (by decide)]

/-- The top cone is contained in the non-bottom cone. -/
theorem topCone_subset_nonBotCone (t : Tree n) (w : List (Fin n)) :
    topCone t w → w ∈ nonBotCone t := by
  intro ha hc
  have ht := (Safety.trace_eq_top_iff _ _).mpr ha
  have hb := (Safety.trace_eq_bot_iff _ _).mpr hc
  exact Tree.bot_ne_top (hb.symm.trans ht)

/-- The non-bottom cone of the dual is the complement of the top cone. -/
@[simp] theorem nonBotCone_dual (t : Tree n) (w : List (Fin n)) :
    w ∈ nonBotCone (Tree.dual t) ↔ ¬ topCone t w :=
  (hasLabel_dual t w Sym.bot).not

/-- The top cone of the dual is the complement of the non-bottom cone. -/
@[simp] theorem topCone_dual (t : Tree n) (w : List (Fin n)) :
    topCone (Tree.dual t) w ↔ w ∉ nonBotCone t := by
  simp only [topCone, nonBotCone_mem, hasLabel_dual, Sym.flip, not_not]

/-- The covariant order is inclusion of non-bottom cones together with reverse inclusion of
the non-bottom cones of the duals. -/
theorem order_iff (t u : Tree n) :
    t ≤ u ↔ nonBotCone t ≤ nonBotCone u ∧
      nonBotCone (Tree.dual u) ≤ nonBotCone (Tree.dual t) := by
  rw [cov_le_iff_safe]
  constructor
  · intro h
    refine ⟨fun w ht hu => ht ((h w).2 hu), fun w hu => ?_⟩
    exact (nonBotCone_dual t w).mpr fun ht => (nonBotCone_dual u w).mp hu ((h w).1 ht)
  · rintro ⟨hc, ha⟩ w
    refine ⟨fun ht => ?_, fun hu => ?_⟩
    · by_contra hu
      exact (nonBotCone_dual t w).mp (ha ((nonBotCone_dual u w).mpr hu)) ht
    · by_contra ht
      exact hc ht hu

/-- A covering pair of prefix-closed sets specifying a tree: `nonBot` is the desired non-bottom
cone and `nonTop` is the complement of the desired top cone. -/
structure Pair (n : ℕ) where
  /-- Prefix-closed set of non-bottom paths. -/
  nonBot : Descriptive.tree (Fin n)
  /-- Prefix-closed complement of the top cone. -/
  nonTop : Descriptive.tree (Fin n)
  /-- Every word belongs to at least one of the two sets. -/
  cover : ∀ w, w ∈ nonBot ∨ w ∈ nonTop

/-- Restrict a covering pair to paths beginning with direction `b`. -/
def Pair.child (p : Pair n) (b : Fin n) : Pair n :=
  ⟨Descriptive.Tree.subAt p.nonBot [b], Descriptive.Tree.subAt p.nonTop [b],
    fun w => p.cover (b :: w)⟩

section Realize

open Classical

private noncomputable def pairFn (p : Pair n) : List (Fin n) → Option Sym
  | [] => if [] ∉ p.nonBot then some Sym.bot else
      if [] ∉ p.nonTop then some Sym.top else some Sym.f
  | b :: w => if [] ∈ p.nonBot ∧ [] ∈ p.nonTop then pairFn (p.child b) w else none

private theorem pairFn_child (p : Pair n) (w : List (Fin n)) (b : Fin n) :
    (pairFn p (w ++ [b])).isSome ↔ pairFn p w = some Sym.f := by
  induction w generalizing p with
  | nil =>
    simp only [List.nil_append, pairFn]
    split_ifs <;> simp_all
  | cons a w ih =>
    simp only [List.cons_append, pairFn]
    split_ifs <;> simp_all

/-- Realize a covering pair of prefix-closed sets as a tree. -/
noncomputable def realize (p : Pair n) : Tree n where
  fn := pairFn p
  wf := by
    refine ⟨?_, pairFn_child p⟩
    simp only [pairFn]
    split_ifs <;> simp

/-- If `[] ∉ p.nonBot`, then `realize p = ⊥`. -/
theorem realize_bot (p : Pair n) (h : [] ∉ p.nonBot) : realize p = Tree.bot := by
  apply (Tree.root_eq_bot_iff _).mp
  simp [realize, pairFn, h]

/-- If `[] ∉ p.nonTop`, then `realize p = ⊤`. -/
theorem realize_top (p : Pair n) (h : [] ∉ p.nonTop) : realize p = Tree.top := by
  have hc : [] ∈ p.nonBot := (p.cover []).resolve_right h
  apply (Tree.root_eq_top_iff _).mp
  simp [realize, pairFn, h, hc]

/-- If `[]` belongs to both sets, then `realize p` is the constructor node of the realizations
of its children. -/
theorem realize_node (p : Pair n) (hc : [] ∈ p.nonBot) (hn : [] ∈ p.nonTop) :
    realize p = Tree.node (fun i => realize (p.child i)) := by
  ext1 w
  cases w <;> simp [realize, pairFn, hc, hn]

/-- `realize p` has non-bottom cone `p.nonBot` and top cone complement `p.nonTop`. -/
theorem realize_observations (p : Pair n) (w : List (Fin n)) :
    (w ∈ nonBotCone (realize p) ↔ w ∈ p.nonBot) ∧
    (topCone (realize p) w ↔ w ∉ p.nonTop) := by
  induction w generalizing p with
  | nil =>
    by_cases hc : [] ∈ p.nonBot
    · by_cases hn : [] ∈ p.nonTop
      · rw [realize_node p hc hn]
        simp [topCone, hc, hn]
      · rw [realize_top p hn]
        simp [hc, hn]
    · have hn := (p.cover []).resolve_left hc
      rw [realize_bot p hc]
      simp [hc, hn]
  | cons b w ih =>
    by_cases hc : [] ∈ p.nonBot
    · by_cases hn : [] ∈ p.nonTop
      · rw [realize_node p hc hn]
        have hh := ih (p.child b)
        simpa [nonBotCone_node, topCone, Pair.child,
          Safety.hasLabel_node_cons _ _ _ Sym.bot (by decide),
          Safety.hasLabel_node_cons _ _ _ Sym.top (by decide)] using hh
      · have hn' : b :: w ∉ p.nonTop :=
          fun h => hn (Descriptive.Tree.mem_of_prefix List.nil_prefix h)
        have hc' := (p.cover (b :: w)).resolve_right hn'
        rw [realize_top p hn]
        simp [hc', hn']
    · have hc' : b :: w ∉ p.nonBot := fun h => hc (Descriptive.Tree.mem_of_prefix List.nil_prefix h)
      have hn' := (p.cover (b :: w)).resolve_left hc'
      rw [realize_bot p hc]
      simp [hc', hn']

/-- The non-bottom cone of `realize p` is `p.nonBot`. -/
@[simp] theorem nonBotCone_realize (p : Pair n) : nonBotCone (realize p) = p.nonBot := by
  ext w
  exact (realize_observations p w).1

end Realize

end DeciENSSE.Core.Full.AC
