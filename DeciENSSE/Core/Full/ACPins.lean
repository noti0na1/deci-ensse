import DeciENSSE.Core.Full.Observations

/-! # Ground bounds for path observations

Finite spine trees translate path observations (`Observation`) into equivalent lower or upper
ground bounds (`GroundBound`).

## Main declarations

- `ACPins.lower`: finite spine tree placing `g` at a path `w` and `⊥` at all off-path children.
- `ACPins.le_dual_iff`: duality reverses a comparison with a finite ground tree.
- `Observation.bound`, `observation_bound`: equivalent ground bound for any observation.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ}

namespace ACPins

/-- Finite spine tree placing `g` at the end of path `w`, with `⊥` at all off-path children. -/
def lower : List (Fin n) → FTree n → FTree n
  | [], g => g
  | i :: w, g => .node (fun j => if j = i then lower w g else .bot)

/-- Comparing `lower w g` below `t` reduces to comparing `g` below `Safety.trace t w`. -/
theorem lower_le_iff (w : List (Fin n)) (g : FTree n) (hg : g.toTree ≠ Tree.bot)
    (t : Tree n) :
    (lower w g).toTree ≤ t ↔ g.toTree ≤ Safety.trace t w := by
  induction w generalizing t with
  | nil => rfl
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp [lower, hg]
    · simp [lower]
    · simp only [lower, FTree.toTree_node, Tree.node_le_node_iff,
        Safety.trace_cons, Safety.descend_node]
      rw [← ih]
      constructor
      · intro h
        simpa using h i
      · intro h j
        by_cases hj : j = i <;> simp [hj, h]

/-- `f(⊥, …, ⊥) ≤ t` holds if and only if `t` is non-bottom. -/
theorem node_bot_le_iff (t : Tree n) :
    Tree.node (fun _ => Tree.bot) ≤ t ↔ t ≠ Tree.bot := by
  rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩ <;>
    simp [Tree.node_le_node_iff]

/-- A spine ending in `f(⊥, …, ⊥)` tests membership in the non-bottom cone `AC.nonBotCone`. -/
theorem lower_nonBotCone_iff (t : Tree n) (w : List (Fin n)) :
    (lower w (.node (fun _ => .bot))).toTree ≤ t ↔ w ∈ AC.nonBotCone t := by
  rw [lower_le_iff w _ (by simp), FTree.toTree_node, FTree.toTree_bot, node_bot_le_iff]
  simp only [ne_eq, Safety.trace_eq_bot_iff]
  rfl

/-- A spine ending in `⊤` tests membership in the top cone `AC.topCone`. -/
theorem lower_topCone_iff (t : Tree n) (w : List (Fin n)) :
    (lower w .top).toTree ≤ t ↔ AC.topCone t w := by
  rw [lower_le_iff w _ (by simp), FTree.toTree_top, Tree.top_le_iff, Safety.trace_eq_top_iff]
  rfl

/-- Leaf duality reverses a comparison with a finite ground tree. -/
theorem le_dual_iff (t : Tree n) (g : FTree n) :
    t ≤ g.dual.toTree ↔ g.toTree ≤ Tree.dual t := by
  rw [FTree.dual_toTree, ← dual_le_iff, dual_involutive]

end ACPins

/-- Translate a path observation into an equivalent finite ground bound. -/
def Observation.bound {V : Type*} (o : Observation n V) : GroundBound n V :=
  match o.dual, o.value with
  | false, true => ⟨o.var, true, ACPins.lower o.word (.node (fun _ => .bot))⟩
  | false, false => ⟨o.var, false, (ACPins.lower o.word .top).dual⟩
  | true, true => ⟨o.var, false, (ACPins.lower o.word (.node (fun _ => .bot))).dual⟩
  | true, false => ⟨o.var, true, ACPins.lower o.word .top⟩

/-- The ground bound `o.bound` holds covariantly if and only if the observation `o` holds. -/
theorem observation_bound {V : Type*} (ρ : V → Tree n) (o : Observation n V) :
    o.bound.Holds (fun _ => false) ρ ↔ o.Holds ρ := by
  obtain ⟨s, v, w, b⟩ := o
  cases s <;> cases b <;>
    simp only [Observation.bound, GroundBound.Holds, treeLe_false_iff_le,
      Observation.Holds, Bool.false_eq_true, ite_false, ite_true]
  · rw [ACPins.le_dual_iff, ACPins.lower_topCone_iff, AC.topCone_dual]
  · exact ACPins.lower_nonBotCone_iff _ _
  · rw [AC.nonBotCone_dual, not_not]
    exact ACPins.lower_topCone_iff _ _
  · rw [ACPins.le_dual_iff]
    exact ACPins.lower_nonBotCone_iff _ _

end DeciENSSE.Core.Full
