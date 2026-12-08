import DeciENSSE.Core.Full.ACPins
import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Mixed.Horn.LeafHorn
import DeciENSSE.TreeClass

/-! # Transferring entailment through observations

Whenever a visible assignment `ρ` has no hidden extension solving `ψ`, at most two signed leaf-atom
observations holding in `ρ` suffice to obstruct extensibility for every assignment realizing them
(`exists_observations_of_not_extends`). Realizing such observations within a tree class
(`TwoObservationRealization`) and keeping visible tuples fixed when choosing hidden witnesses
(`ClassExtension`) transfers existential entailment between arbitrary trees and that class
(`existsEntailsTIn_iff_of_transfer`). Converting each observation into a finite ground bound
(`Observation.bound`) reduces observation realization to `BoundRealization`.

## Main declarations

- `Observation`, `Observation.Holds`, `exists_observations_of_not_extends`: at most two observations
  retain any failed extension.
- `Observation.bound`, `observation_bound_mixed`: encoding observations as finite ground bounds.
- `TwoObservationRealization`, `ClassExtension`, `BoundRealization`: transfer obligations.
- `existsEntailsTIn_iff_of_transfer`, `existsEntailsTReg_iff_of_transfer`,
  `existsEntailsTFin_iff_of_transfer`: entailment transfer to regular and finite trees.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ}

/-- A signed leaf atom together with a polarity flag asserting (`true`) or denying (`false`) its
membership in `configSet c ρ`. -/
abbrev Observation (n : ℕ) (V : Type*) := Config n V × Bool

/-- Interpret an observation on a tree assignment `ρ`. -/
def Observation.Holds {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n)
    (o : Observation n V) : Prop :=
  if o.2 then o.1 ∈ configSet c ρ else o.1 ∉ configSet c ρ

/-- Any atom in the hull of `visibleSeeds c ρ` either is forced by facts of `ψ` in every solution,
or has a single visible seed ancestor in `ρ`. -/
private theorem hull_ancestor {X Z : Type*} {c : Fin n → Bool}
    {ψ : List (LitT n (X ⊕ Z))} {ρ : X → Tree n} {b : Config n (X ⊕ Z)}
    (hb : b ∈ hull c ψ (visibleSeeds c ρ)) :
    (∀ τ, SatT c τ ψ → b ∈ configSet c τ) ∨
    ∃ a : Observation n X, a.Holds c ρ ∧ ∀ ρ' σ,
      a.Holds c ρ' → SatT c (Sum.elim ρ' σ) ψ →
      b ∈ configSet c (Sum.elim ρ' σ) := by
  obtain ⟨f, hf | ⟨a, ha, rfl⟩, hr⟩ := hb
  · exact Or.inl fun τ ht => hr.mem_of_closed ((sat_iff_isSolution τ).mp ht).closed
      (((sat_iff_isSolution τ).mp ht).facts hf)
  · exact Or.inr ⟨(a, true), ha, fun _ _ hp ht =>
      hr.mem_of_closed ((sat_iff_isSolution _).mp ht).closed hp⟩

/-- Failure of `ρ` to extend to a solution of `ψ` is witnessed by at most two observations holding
in `ρ`: no assignment satisfying those observations extends to `ψ`. -/
theorem exists_observations_of_not_extends {X Z : Type*} {c : Fin n → Bool}
    {ψ : List (LitT n (X ⊕ Z))}
    (ρ : X → Tree n) (hne : ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ) :
    ∃ O : List (Observation n X), O.length ≤ 2 ∧ (∀ o ∈ O, o.Holds c ρ) ∧
      ∀ ρ', (∀ o ∈ O, o.Holds c ρ') → ¬ ∃ σ, SatT c (Sum.elim ρ' σ) ψ := by
  classical
  by_cases hn : Avoids ψ (hull c ψ (visibleSeeds c ρ))
  · by_cases hc : Consistent (hull c ψ (visibleSeeds c ρ))
    · have hv : ¬ restrict (hull c ψ (visibleSeeds c ρ)) ⊆ configSet c ρ :=
        fun hv => hne ((extends_iff_hull ρ ψ).mpr ⟨hn, hc, hv⟩)
      obtain ⟨b, hb, hnb⟩ := Set.not_subset.mp hv
      have hnb' : Observation.Holds c ρ (b, false) := hnb
      rcases hull_ancestor hb with hf | ⟨a, ha, hp⟩
      · refine ⟨[(b, false)], by simp, List.forall_mem_singleton.mpr hnb', ?_⟩
        rintro ρ' hO ⟨σ, hs⟩
        exact (hO (b, false) (by simp) : Observation.Holds c ρ' (b, false)) (hf _ hs)
      · refine ⟨[a, (b, false)], by simp,
          List.forall_mem_cons.mpr ⟨ha, List.forall_mem_singleton.mpr hnb'⟩, ?_⟩
        rintro ρ' hO ⟨σ, hs⟩
        exact (hO (b, false) (by simp) : Observation.Holds c ρ' (b, false))
          (hp ρ' σ (hO a (by simp)) hs)
    · simp only [Consistent] at hc
      push Not at hc
      obtain ⟨p, q, hpq, hp, hq, _⟩ := hc
      rcases hull_ancestor hp with hf | ⟨a, ha, hpa⟩ <;>
        rcases hull_ancestor hq with hg | ⟨b, hb, hpb⟩
      · refine ⟨[], by simp, by simp, ?_⟩
        rintro ρ' - ⟨σ, hs⟩
        exact ((sat_iff_isSolution _).mp hs).consistent hpq (hf _ hs) (hg _ hs)
      · refine ⟨[b], by simp, List.forall_mem_singleton.mpr hb, ?_⟩
        rintro ρ' hO ⟨σ, hs⟩
        exact ((sat_iff_isSolution _).mp hs).consistent hpq (hf _ hs)
          (hpb ρ' σ (hO b (by simp)) hs)
      · refine ⟨[a], by simp, List.forall_mem_singleton.mpr ha, ?_⟩
        rintro ρ' hO ⟨σ, hs⟩
        exact ((sat_iff_isSolution _).mp hs).consistent hpq (hpa ρ' σ (hO a (by simp)) hs)
          (hg _ hs)
      · refine ⟨[a, b], by simp,
          List.forall_mem_cons.mpr ⟨ha, List.forall_mem_singleton.mpr hb⟩, ?_⟩
        rintro ρ' hO ⟨σ, hs⟩
        exact ((sat_iff_isSolution _).mp hs).consistent hpq
          (hpa ρ' σ (hO a (by simp)) hs) (hpb ρ' σ (hO b (by simp)) hs)
  · simp only [Avoids, not_forall, not_not] at hn
    obtain ⟨p, hp, hforb⟩ := hn
    rcases hull_ancestor hp with hf | ⟨a, ha, hpa⟩
    · refine ⟨[], by simp, by simp, ?_⟩
      rintro ρ' - ⟨σ, hs⟩
      exact ((sat_iff_isSolution _).mp hs).avoids (hf _ hs) hforb
    · refine ⟨[a], by simp, List.forall_mem_singleton.mpr ha, ?_⟩
      rintro ρ' hO ⟨σ, hs⟩
      exact ((sat_iff_isSolution _).mp hs).avoids (hpa ρ' σ (hO a (by simp)) hs) hforb

/-- Equivalent covariant observation on variance-normalized trees. -/
def Observation.normalized {V : Type*} (o : Observation n V) : Full.Observation n V :=
  ⟨!o.1.2.1, o.1.1, o.1.2.2, !o.2⟩

/-- `o.normalized` on normalized trees is equivalent to `o` under variance `c`. -/
theorem observation_normalized {V : Type*} (c : Fin n → Bool)
    (ρ : V → Tree n) (o : Observation n V) :
    o.normalized.Holds (fun v => Tree.normalize c false (ρ v)) ↔ o.Holds c ρ := by
  obtain ⟨⟨v, s, w⟩, b⟩ := o
  cases s <;> cases b <;>
    simp only [Observation.normalized, Full.Observation.Holds, Observation.Holds,
      configSet, Set.mem_ofPred_eq, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true]
  · simpa only [leaf, Set.mem_ofPred_eq] using
      AC.nonBotCone_dual (Tree.normalize c false (ρ v)) w
  · simpa only [leaf, Set.mem_ofPred_eq, not_not] using
      (AC.nonBotCone_dual (Tree.normalize c false (ρ v)) w).not
  · simpa only [not_not] using (leaf_minus c (ρ v) w).not.symm
  · exact (leaf_minus c (ρ v) w).symm

/-- Finite ground bound equivalent to an observation under variance `c`. -/
def Observation.bound {V : Type*} (c : Fin n → Bool) (o : Observation n V) : GroundBound n V :=
  let b := o.normalized.bound
  ⟨b.var, b.lower, FTree.normalize c false b.tree⟩

/-- `o.bound c` holds on `ρ` if and only if `o` holds on `ρ`. -/
theorem observation_bound_mixed {V : Type*} (c : Fin n → Bool)
    (ρ : V → Tree n) (o : Observation n V) :
    (o.bound c).Holds c ρ ↔ o.Holds c ρ := by
  rw [← observation_normalized, ← Full.observation_bound]
  simp only [Observation.bound, GroundBound.Holds, FTree.normalize_toTree,
    treeLe_iff_normalize, normalize_involutive, normalize_false_variance]

/-- Obligation to realize up to two observations of a solution of `χ` inside tree class `C`. -/
def TwoObservationRealization {V : Type*} (C : Tree n → Prop) (c : Fin n → Bool)
    (χ : List (LitT n V)) : Prop :=
  ∀ ρ, SatT c ρ χ → ∀ O : List (Observation n V), O.length ≤ 2 →
    (∀ o ∈ O, o.Holds c ρ) →
    ∃ τ, (∀ v, C (τ v)) ∧ SatT c τ χ ∧ ∀ o ∈ O, o.Holds c τ

/-- Obligation that extensible visible tuples in `C` admit hidden extensions in `C`. -/
def ClassExtension {X Z : Type*} (C : Tree n → Prop) (c : Fin n → Bool)
    (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  ∀ ρ, (∀ x, C (ρ x)) → (∃ σ, SatT c (Sum.elim ρ σ) ψ) →
    ∃ σ, (∀ z, C (σ z)) ∧ SatT c (Sum.elim ρ σ) ψ

/-- `TwoObservationRealization` for `φ` and `ClassExtension` for `ψ` transfer entailment between
arbitrary trees and class `C`. -/
theorem existsEntailsTIn_iff_of_transfer {X Z : Type*}
    {C : Tree n → Prop} {c : Fin n → Bool}
    {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (hφ : TwoObservationRealization C c φ) (hψ : ClassExtension C c ψ) :
    ExistsEntailsTIn C c φ ψ ↔ ExistsEntailsT c φ ψ := by
  classical
  constructor
  · intro he ρ _ hs
    by_contra hn
    have hne : ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
      rintro ⟨σ, hσ⟩
      exact hn ⟨σ, fun _ => trivial, hσ⟩
    obtain ⟨O, hO, hρ, hobs⟩ := exists_observations_of_not_extends ρ hne
    obtain ⟨τ, hc, ht, hp⟩ := hφ ρ hs O hO hρ
    obtain ⟨σ, _, hσ⟩ := he τ hc ht
    exact hobs τ hp ⟨σ, hσ⟩
  · intro he ρ hc hs
    obtain ⟨σ, _, hσ⟩ := he ρ (fun _ => trivial) hs
    exact hψ ρ hc ⟨σ, hσ⟩

/-- Regular transfer from observation realization and class extension. -/
theorem existsEntailsTReg_iff_of_transfer {X Z : Type*} {c : Fin n → Bool}
    {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (hφ : TwoObservationRealization IsRegular c φ)
    (hψ : ClassExtension IsRegular c ψ) :
    ExistsEntailsTReg c φ ψ ↔ ExistsEntailsT c φ ψ :=
  (TreeClass.regular.existsEntailsTIn_iff_presentation c φ ψ).symm.trans
    (existsEntailsTIn_iff_of_transfer hφ hψ)

/-- Finite entailment dispatch from conditional finite observation realization and class
extension. -/
theorem existsEntailsTFin_iff_of_transfer {X Z : Type*} {c : Fin n → Bool}
    {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (hφ : SatisfiableIn IsFinite c φ → TwoObservationRealization IsFinite c φ)
    (hψ : SatisfiableIn IsFinite c ψ → ClassExtension IsFinite c ψ) :
    ExistsEntailsTFin c φ ψ ↔
      ¬ SatisfiableIn IsFinite c φ ∨ (SatisfiableIn IsFinite c ψ ∧ ExistsEntailsT c φ ψ) := by
  classical
  refine (TreeClass.finite.existsEntailsTIn_iff_presentation c φ ψ).symm.trans ?_
  change ExistsEntailsTIn IsFinite c φ ψ ↔ _
  by_cases hsφ : SatisfiableIn IsFinite c φ
  · constructor
    · intro he
      have hpφ := hφ hsφ
      obtain ⟨ρ, hc, hs⟩ := hsφ
      obtain ⟨σ, hσc, hσ⟩ := he ρ hc hs
      have hsψ : SatisfiableIn IsFinite c ψ :=
        ⟨Sum.elim ρ σ, (by intro v; cases v <;> simp_all), hσ⟩
      exact Or.inr ⟨hsψ, (existsEntailsTIn_iff_of_transfer hpφ (hψ hsψ)).mp he⟩
    · rintro (hn | ⟨hsψ, he⟩)
      · exact (hn hsφ).elim
      · exact (existsEntailsTIn_iff_of_transfer (hφ hsφ) (hψ hsψ)).mpr he
  · exact ⟨fun _ => Or.inl hsφ, fun _ ρ hc hs => (hsφ ⟨ρ, hc, hs⟩).elim⟩

/-- Realization of arbitrary finite lists of jointly satisfiable ground bounds inside class `C`. -/
def BoundRealization {V : Type*} (C : Tree n → Prop) (c : Fin n → Bool)
    (χ : List (LitT n V)) : Prop :=
  ∀ B : List (GroundBound n V),
    (∃ ρ, SatT c ρ χ ∧ ∀ b ∈ B, b.Holds c ρ) →
    ∃ τ, (∀ v, C (τ v)) ∧ SatT c τ χ ∧ ∀ b ∈ B, b.Holds c τ

/-- Ground-bound realization immediately yields `TwoObservationRealization`. -/
theorem BoundRealization.observations {V : Type*} {C : Tree n → Prop} {c : Fin n → Bool}
    {χ : List (LitT n V)} (h : BoundRealization C c χ) : TwoObservationRealization C c χ := by
  intro ρ hs O _ ho
  obtain ⟨τ, hc, ht, hb⟩ := h (O.map (Observation.bound c))
    ⟨ρ, hs, by simpa only [List.forall_mem_map, observation_bound_mixed] using ho⟩
  exact ⟨τ, hc, ht, by simpa only [List.forall_mem_map, observation_bound_mixed] using hb⟩

end DeciENSSE.Core.Mixed
