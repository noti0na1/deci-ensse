import DeciENSSE.Core.Mixed.Horn.Duality

/-! # Three conditions for existential entailment

For satisfiable systems at arbitrary arity and variance, existential entailment holds if and only
if three conditions on single visible seeds hold (`existsEntailsT_iff_conditions`):

- **(I0)** (`CondI0`): every visible atom in the fact closure of `ψ` lies in the fact closure of
  `φ`.
- **(U)** (`CondU`): no live visible seed of `φ` reaches a forbidden root of `ψ`.
- **(II)** (`CondII`): every visible atom derived by `ψ` from a live visible seed of `φ` lies in
  that seed's closure under `φ`.

Each condition is necessary, and together they ensure that closing the visible atoms of any
solution of `φ` under `ψ` yields a consistent extension solving `ψ`.

## Main declarations

- `CondI0`, `CondU`, `CondII`: the three characterization conditions.
- `existsEntailsT_of_unsat`, `not_existsEntailsT_of_unsat`: the unsatisfiable cases.
- `existsEntailsT_iff_conditions`: characterization for satisfiable systems.
- `condII_iff_moves`: reduction of (II) to pure literal derivations.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ} {X Z : Type*} {c : Fin n → Bool}
  {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

/-- Condition (I0): every visible atom in the fact closure of `ψ` belongs to the fact closure of
`φ`. -/
def CondI0 (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  restrict (leastClosure c ψ) ⊆ leastClosure c φ

/-- Condition (U): no live visible seed of `φ` reaches a forbidden root of `ψ`. -/
def CondU (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ a, Live c φ a → ∀ r, ForbiddenRoot ψ r → ¬ Reach c ψ (visible a) r

/-- Condition (II): every visible atom derived by `ψ` from a live visible seed of `φ` belongs to
that seed's singleton closure under `φ`. -/
def CondII (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ a, Live c φ a → ∀ b : Config n X,
    Reach c ψ (visible a) (visible b) → b ∈ seedClosure c φ a

/-- An unsatisfiable antecedent vacuously entails every existential consequent. -/
theorem existsEntailsT_of_unsat (hφ : ¬ ∃ ρ, SatT c ρ φ) : ExistsEntailsT c φ ψ :=
  fun ρ _ hρ => (hφ ⟨ρ, hρ⟩).elim

/-- A satisfiable antecedent cannot entail an unsatisfiable consequent. -/
theorem not_existsEntailsT_of_unsat (hφ : ∃ ρ, SatT c ρ φ)
    (hψ : ¬ ∃ ρ, SatT c ρ ψ) : ¬ ExistsEntailsT c φ ψ := by
  intro h
  obtain ⟨ρ, hρ⟩ := hφ
  obtain ⟨σ, _, hσ⟩ := h ρ (fun _ => trivial) hρ
  exact hψ ⟨Sum.elim ρ σ, hσ⟩

/-- When `χ` is satisfiable, its fact closure `leastClosure c χ` is a Horn solution. -/
theorem isSolution_leastClosure {V : Type*} {χ : List (LitT n V)} (hχ : ∃ ρ, SatT c ρ χ) :
    IsSolution c χ (leastClosure c χ) :=
  ⟨hull_closed _, (fun {_} => hull_facts _),
    (sat_iff_leastClosure.mp hχ).1, (sat_iff_leastClosure.mp hχ).2⟩

/-- The singleton closure of a live seed is a Horn solution. -/
theorem isSolution_seedClosure {V : Type*} {χ : List (LitT n V)} {a : Config n V}
    (ha : Live c χ a) : IsSolution c χ (seedClosure c χ a) :=
  ⟨hull_closed _, (fun {_} => hull_facts _), (live_iff.mp ha).1, (live_iff.mp ha).2⟩

/-- Entailment from a satisfiable antecedent implies (I0) by extending the least solution. -/
theorem condI0_of_existsEntailsT (hφ : ∃ ρ, SatT c ρ φ)
    (h : ExistsEntailsT c φ ψ) : CondI0 c φ ψ := by
  obtain ⟨T, hT, he⟩ :=
    (existsEntails_iff_isSolution_subset φ ψ).mp h _ (isSolution_leastClosure hφ)
  intro a ha
  rw [← he]
  exact leastClosure_subset hT ha

/-- Entailment implies (U): extending the singleton closure of any live seed avoids all forbidden
roots of `ψ`. -/
theorem condU_of_existsEntailsT (h : ExistsEntailsT c φ ψ) : CondU c φ ψ := by
  intro a ha r hr hreach
  obtain ⟨T, hT, he⟩ := (existsEntails_iff_isSolution_subset φ ψ).mp h _ (isSolution_seedClosure ha)
  have hat : visible a ∈ T := by
    change a ∈ restrict T
    rw [he]
    exact mem_seedClosure.mpr (Or.inr .refl)
  exact hT.avoids (hreach.mem_of_closed hT.closed hat) hr

/-- Entailment implies (II): extending the singleton closure of any live seed adds no new visible
atom. -/
theorem condII_of_existsEntailsT (h : ExistsEntailsT c φ ψ) : CondII c φ ψ := by
  intro a ha b hr
  obtain ⟨T, hT, he⟩ := (existsEntails_iff_isSolution_subset φ ψ).mp h _ (isSolution_seedClosure ha)
  have hat : visible a ∈ T := by
    change a ∈ restrict T
    rw [he]
    exact mem_seedClosure.mpr (Or.inr .refl)
  rw [← he]
  exact hr.mem_of_closed hT.closed hat

/-- An atom belongs to the hull of visible seeds `S` if and only if it belongs to `leastClosure c ψ`
or is reachable from some seed in `S`. -/
theorem mem_hull_visible {S : Set (Config n X)} {b : Config n (X ⊕ Z)} :
    b ∈ hull c ψ (visible '' S) ↔
      b ∈ leastClosure c ψ ∨ ∃ a ∈ S, Reach c ψ (visible a) b := by
  constructor
  · rintro ⟨f, hf | ⟨a, ha, rfl⟩, hr⟩
    · exact Or.inl (mem_leastClosure.mpr ⟨f, hf, hr⟩)
    · exact Or.inr ⟨a, ha, hr⟩
  · rintro (hm | ⟨a, ha, hr⟩)
    · obtain ⟨f, hf, hr⟩ := mem_leastClosure.mp hm
      exact ⟨f, Or.inl hf, hr⟩
    · exact ⟨visible a, Or.inr ⟨a, ha, rfl⟩, hr⟩

/-- Under (I0) and (II), closing the visible seeds of a solution of `φ` under `ψ` adds no new
visible atom. -/
theorem restrict_hull_subset (hI : CondI0 c φ ψ) (hII : CondII c φ ψ)
    {S : Set (Config n X)} (hS : IsSolution c φ S) :
    restrict (hull c ψ (visible '' S)) ⊆ S := by
  intro b hb
  rcases mem_hull_visible.mp hb with hm | ⟨a, ha, hr⟩
  · exact leastClosure_subset hS (hI hm)
  · exact seedClosure_subset hS ha (hII a ⟨S, hS, ha⟩ b hr)

/-- Under (U), closing the visible seeds of a solution of `φ` under a satisfiable `ψ` avoids all
forbidden roots of `ψ`. -/
theorem avoids_hull_visible (hψ : ∃ ρ, SatT c ρ ψ) (hU : CondU c φ ψ)
    {S : Set (Config n X)} (hS : IsSolution c φ S) : Avoids ψ (hull c ψ (visible '' S)) := by
  intro r hr hforb
  rcases mem_hull_visible.mp hr with hm | ⟨a, ha, hreach⟩
  · exact (sat_iff_leastClosure.mp hψ).1 hm hforb
  · exact hU a ⟨S, hS, ha⟩ r hforb hreach

/-- Under (I0), a fact-forced atom of `ψ` cannot collide with an opposite atom derived from a
visible seed in a solution of `φ`. -/
theorem no_unit_seed_collision (hI : CondI0 c φ ψ)
    {S : Set (Config n X)} (hS : IsSolution c φ S)
    {q : X} {s : Bool} {u : List (Fin n)} (ha : (q, s, u) ∈ S)
    {v : X ⊕ Z} {t : Bool} {w : List (Fin n)}
    (hm : (v, t, w) ∈ leastClosure c ψ)
    (hr : Reach c ψ (visible (q, s, u)) (v, !t, w)) : False := by
  obtain ⟨f, hf, hfr⟩ := mem_leastClosure.mp hm
  obtain ⟨δ, hδ⟩ := collision_return hfr hr
  have hforce : (q, !s, u ++ δ) ∈ leastClosure c φ := hI (mem_leastClosure.mpr ⟨f, hf, hδ⟩)
  exact hS.consistent.not_flip
    ((reach_extend q s u δ).mem_of_closed hS.closed ha) (leastClosure_subset hS hforce)

/-- Under (I0) and (II), closing the visible seeds of a solution of `φ` under a satisfiable `ψ` is
consistent. -/
theorem consistent_hull_visible (hψ : ∃ ρ, SatT c ρ ψ)
    (hI : CondI0 c φ ψ) (hII : CondII c φ ψ)
    {S : Set (Config n X)} (hS : IsSolution c φ S) : Consistent (hull c ψ (visible '' S)) := by
  intro p q hpq hp hq
  cases hpq with
  | pair v w =>
    rcases mem_hull_visible.mp hp with hmp | ⟨a, ha, hra⟩ <;>
      rcases mem_hull_visible.mp hq with hmq | ⟨b, hb, hrb⟩
    · exact (sat_iff_leastClosure.mp hψ).2 (.pair v w) hmp hmq
    · rcases b with ⟨q, s, u⟩
      exact no_unit_seed_collision hI hS hb hmp hrb
    · rcases a with ⟨q, s, u⟩
      exact no_unit_seed_collision hI hS ha hmq hra
    · rcases b with ⟨q, s, u⟩
      obtain ⟨δ, hδ⟩ := collision_return hra hrb
      have hret := hII a ⟨S, hS, ha⟩ (q, !s, u ++ δ) hδ
      exact hS.consistent.not_flip
        ((reach_extend q s u δ).mem_of_closed hS.closed hb) (seedClosure_subset hS ha hret)

/-- For a satisfiable consequent `ψ`, conditions (I0), (U), and (II) imply existential
entailment. -/
theorem existsEntailsT_of_three_conditions (hψ : ∃ ρ, SatT c ρ ψ)
    (hI : CondI0 c φ ψ) (hU : CondU c φ ψ) (hII : CondII c φ ψ) :
    ExistsEntailsT c φ ψ := by
  intro ρ _ hρ
  have hS := (sat_iff_isSolution ρ).mp hρ
  obtain ⟨σ, hσ⟩ := (extends_iff_hull ρ ψ).mpr
    ⟨avoids_hull_visible hψ hU hS, consistent_hull_visible hψ hI hII hS,
      restrict_hull_subset hI hII hS⟩
  exact ⟨σ, fun _ => trivial, hσ⟩

/-- For satisfiable systems, existential entailment holds if and only if (I0), (U), and (II)
hold. -/
theorem existsEntailsT_iff_conditions (hφ : ∃ ρ, SatT c ρ φ) (hψ : ∃ ρ, SatT c ρ ψ) :
    ExistsEntailsT c φ ψ ↔ CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ :=
  ⟨fun h => ⟨condI0_of_existsEntailsT hφ h, condU_of_existsEntailsT h,
      condII_of_existsEntailsT h⟩,
    fun ⟨hI, hU, hII⟩ => existsEntailsT_of_three_conditions hψ hI hU hII⟩

/-- Condition (II) needs only pure literal derivations from live seeds: any right extension moves to
the seed, preserving liveness and shrinking the singleton closure. -/
theorem condII_iff_moves : CondII c φ ψ ↔
    ∀ a b : Config n X, Live c φ a →
      Moves c ψ (visible a) (visible b) → b ∈ seedClosure c φ a := by
  constructor
  · intro h a b ha hr
    exact h a ha b (moves_reach hr)
  · intro h a ha b hr
    rcases a with ⟨p, s, u⟩
    obtain ⟨α, hα⟩ := reach_iff_moves.mp hr
    exact seedClosure_extend_subset p s u α (h (p, s, u ++ α) b (live_extend α ha) hα)

end DeciENSSE.Core.Mixed
