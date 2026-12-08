import DeciENSSE.Trees.Normalization

/-! # Variance-parameterized subtyping order

`Tree.Le c t u` compares labels at all paths present in both trees, reversing the comparison at
paths of odd polarity. Constructor nodes compare childwise, reversed at contravariant positions.
The covariant order (`≤`) remains the `PartialOrder` instance on `Tree n`.

## Main declarations

- `Tree.Le`, `treeLe_iff_normalize`: the order with variance is the covariant order on normalized
  trees.
- `treeLe_refl`, `treeLe_trans`, `treeLe_antisymm`: partial-order properties.
- `node_treeLe_node_iff`, `treeLe_iff_root_cases`: root-case characterization.
- `treeLe_iff_normalize_true`: order characterization via normalization at polarity `true`.
-/

namespace DeciENSSE

open Tree

variable {n : ℕ}

/-- The subtyping order with variance `c`: labels at shared paths compare according to path
polarity. -/
def Tree.Le (c : Fin n → Bool) (t u : Tree n) : Prop :=
  ∀ π a b, t.fn π = some a → u.fn π = some b → Sym.LeP (polarity c π) a b

/-- The order with variance agrees with the covariant order after normalization. -/
theorem treeLe_iff_normalize (c : Fin n → Bool) (t u : Tree n) :
    Tree.Le c t u ↔ Tree.normalize c false t ≤ Tree.normalize c false u := by
  constructor
  · intro h π a b ha hb
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    simpa using (Sym.leP_iff_flip (polarity c π) a' b').mp (h π a' b' ha' hb')
  · intro h π a b ha hb
    apply (Sym.leP_iff_flip (polarity c π) a b).mpr
    exact h π _ _ (by simp [ha]) (by simp [hb])

/-- Under an all-covariant variance, `Tree.Le` coincides with the covariant order `≤`. -/
@[simp] theorem treeLe_false_iff_le (t u : Tree n) :
    Tree.Le (fun _ => false) t u ↔ t ≤ u := by
  rw [treeLe_iff_normalize]
  simp

/-- The variance order is reflexive. -/
theorem treeLe_refl (c : Fin n → Bool) (t : Tree n) : Tree.Le c t t :=
  (treeLe_iff_normalize c t t).mpr le_rfl

/-- The variance order is antisymmetric. -/
theorem treeLe_antisymm {c : Fin n → Bool} {t u : Tree n}
    (htu : Tree.Le c t u) (hut : Tree.Le c u t) : t = u :=
  normalize_injective c false (le_antisymm ((treeLe_iff_normalize c t u).mp htu)
    ((treeLe_iff_normalize c u t).mp hut))

/-- Normalized trees compare covariantly in the same direction as the originals when `p = false`,
and in the reverse direction when `p = true`. -/
theorem normalize_le_normalize_iff (c : Fin n → Bool) (p : Bool) (t u : Tree n) :
    Tree.normalize c p t ≤ Tree.normalize c p u ↔
      if p then Tree.Le c u t else Tree.Le c t u := by
  cases p <;> simp [treeLe_iff_normalize]

/-- `⊥` is the least tree for every variance. -/
@[simp] theorem bot_treeLe (c : Fin n → Bool) (t : Tree n) : Tree.Le c bot t := by
  rw [treeLe_iff_normalize]
  simp

/-- `⊤` is the greatest tree for every variance. -/
@[simp] theorem treeLe_top (c : Fin n → Bool) (t : Tree n) : Tree.Le c t top := by
  rw [treeLe_iff_normalize]
  simp

/-- Only `⊥` lies below `⊥`. -/
@[simp] theorem treeLe_bot_iff (c : Fin n → Bool) (t : Tree n) : Tree.Le c t bot ↔ t = bot :=
  ⟨fun h => treeLe_antisymm h (bot_treeLe c t), fun h => h ▸ treeLe_refl c bot⟩

/-- Only `⊤` lies above `⊤`. -/
@[simp] theorem top_treeLe_iff (c : Fin n → Bool) (t : Tree n) : Tree.Le c top t ↔ t = top :=
  ⟨fun h => treeLe_antisymm (treeLe_top c t) h, fun h => h ▸ treeLe_refl c top⟩

/-- Constructor nodes compare childwise, reversed at contravariant positions. -/
@[simp] theorem node_treeLe_node_iff (c : Fin n → Bool) (a b : Fin n → Tree n) :
    Tree.Le c (node a) (node b) ↔
      ∀ i, if c i then Tree.Le c (b i) (a i) else Tree.Le c (a i) (b i) := by
  rw [treeLe_iff_normalize]
  simp only [normalize_node, Bool.false_xor, node_le_node_iff, normalize_le_normalize_iff]

/-- The variance order is transitive. -/
theorem treeLe_trans {c : Fin n → Bool} {t u v : Tree n}
    (htu : Tree.Le c t u) (huv : Tree.Le c u v) : Tree.Le c t v :=
  (treeLe_iff_normalize c t v).mpr (le_trans ((treeLe_iff_normalize c t u).mp htu)
    ((treeLe_iff_normalize c u v).mp huv))

/-- Root-case characterization of the variance order: `t = ⊥`, `u = ⊤`, or both are constructor
nodes with oriented child comparisons. -/
theorem treeLe_iff_root_cases (c : Fin n → Bool) (t u : Tree n) :
    Tree.Le c t u ↔ t = bot ∨ u = top ∨
      ∃ a b, t = node a ∧ u = node b ∧
        ∀ i, if c i then Tree.Le c (b i) (a i) else Tree.Le c (a i) (b i) := by
  constructor
  · intro h
    rcases t.eq_bot_or_eq_top_or_node with ht | rfl | ⟨a, rfl⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl ((top_treeLe_iff c u).mp h))
    · rcases u.eq_bot_or_eq_top_or_node with rfl | hu | ⟨b, rfl⟩
      · exact False.elim (node_ne_bot a ((treeLe_bot_iff c _).mp h))
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr ⟨a, b, rfl, rfl, (node_treeLe_node_iff ..).mp h⟩)
  · rintro (rfl | rfl | ⟨a, b, rfl, rfl, h⟩)
    · exact bot_treeLe c u
    · exact treeLe_top c t
    · exact (node_treeLe_node_iff ..).mpr h

/-- `Tree.Le c t u` holds if and only if normalizing `u` at polarity `true` lies below
normalizing `t` at polarity `true`. -/
theorem treeLe_iff_normalize_true (c : Fin n → Bool) (t u : Tree n) :
    Tree.Le c t u ↔ Tree.normalize c true u ≤ Tree.normalize c true t := by
  rw [treeLe_iff_normalize, normalize_true, normalize_true, dual_le_iff]

end DeciENSSE
