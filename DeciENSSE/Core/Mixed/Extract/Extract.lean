import DeciENSSE.Core.Mixed.Summaries.Membership
import DeciENSSE.Core.Words.TwoWordInstance

/-! # Extracted two-word instances

For signed visible variables `p` and `q`, `extractedInstance c φ ψ p q` is the two-word instance
whose holes are the failures of condition (II) at seed `p` and derived visible variable `q` once
(U) holds. In a hole `(u, t)`, the target `t` is the path of the seed `(p, t)` and the spine `u`
is the path of the visible atom `(q, u)` derived from it by `ψ`:

- The spine is read by the lower automaton of `signedSys c φ` from `q`; it is safe if and only if
  `(q, u) ∉ leastClosure c φ` (`extractedInstance_safe`).
- The target is read by `targetDFA c φ ψ p`; a cut is rejected when its prefix has neither
  antecedent unit-deadness nor consequent root-deadness (`extractedInstance_firstRej_isSome`).
- A cross comparison is admitted when the antecedent upper summary along `t` meets the antecedent
  lower summary along `u` (`extractedInstance_event_iff`).
- The head automata track `signedSys c ψ` from `q` and `p`, so head events correspond to pure
  literal derivations of `ψ` from `(p, t)` to `(q, u)` (`extractedInstance_head`).
- Target self-events correspond to `SelfEvent` of the seed (`extractedInstance_selfEvent_at_iff`).

## Main declarations

- `extractedInstance`: the extracted two-word hole instance.
- `extractedInstance_forcedHeads`: extracted instances satisfy `ForcedHeads`.
- `extractedInstance_isHole_iff`: holes correspond to live failures of condition (II).
- `condII_iff_no_holes`, `existsEntailsT_iff_no_extracted_hole`: reduction of existential
  entailment to absence of extracted holes.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- The extracted two-word instance for seed `p` and visible variable `q`. -/
def extractedInstance (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))
    (p q : X × Bool) : TwoWordInstance (Fin n) (Finset (X × Bool)) (TargetState X Z)
      (Finset ((X ⊕ Z) × Bool)) (Finset ((X ⊕ Z) × Bool)) where
  A := Automata.lower (signedSys c φ) q
  B := targetDFA c φ ψ p
  A' := Automata.lower (signedSys c ψ) (.inl q.1, q.2)
  B' := Automata.upper (signedSys c ψ) (.inl p.1, p.2)
  bad := Finset.univ.filter fun Q => (Q ∩ factReachableVariables c φ).Nonempty
  rej := targetRej c φ ψ
  admit := Finset.univ.filter fun S => (S.1 ∩ S.2.1).Nonempty
  head := Finset.univ.filter fun S => (S.1 ∩ S.2).Nonempty
  selfAdmit := targetSelfAdmit

variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
variable (p q : X × Bool)

/-- A spine–target cut pair is admitted if and only if the antecedent upper summary along `t` meets
the antecedent lower summary along `u`. -/
theorem extractedInstance_admit_iff (u t : List (Fin n)) (s e : ℕ) :
    ((extractedInstance c φ ψ p q).A.atCut u s, (extractedInstance c φ ψ p q).B.atCut t e) ∈
      (extractedInstance c φ ψ p q).admit ↔
    (Automata.P (signedSys c φ) p (t.take e) ∩
      Automata.Q (signedSys c φ) q (u.take s)).Nonempty := by
  simp only [extractedInstance, Finset.mem_filter, Finset.mem_univ, true_and,
    Automata.lower_atCut, (targetDFA_atCut p t e).1, Finset.inter_comm]

/-- A target cut is rejected if and only if its prefix is neither unit-dead in `φ` nor root-dead in
`ψ`. -/
theorem extractedInstance_rej_iff (t : List (Fin n)) (e : ℕ) :
    (extractedInstance c φ ψ p q).B.atCut t e ∈ (extractedInstance c φ ψ p q).rej ↔
      ¬ UnitDead c φ p (t.take e) ∧ ¬ RootDead c ψ p (t.take e) :=
  targetDFA_rej_atCut p t e

/-- The target has a rejected cut if and only if the whole target `t` is neither unit-dead in `φ`
nor root-dead in `ψ` (since both deadness predicates descend to prefixes). -/
theorem extractedInstance_firstRej_isSome (t : List (Fin n)) :
    ((extractedInstance c φ ψ p q).firstRej t).isSome = true ↔
      ¬ UnitDead c φ p t ∧ ¬ RootDead c ψ p t := by
  constructor
  · intro h
    cases hj : (extractedInstance c φ ψ p q).firstRej t with
    | none => simp [hj] at h
    | some j =>
      obtain ⟨hr, _, _⟩ := ((extractedInstance c φ ψ p q).firstRej_eq_some_iff t j).mp hj
      obtain ⟨ht, hu⟩ := (extractedInstance_rej_iff p q t j).mp hr
      exact ⟨fun hd => ht (unitDead_prefix (u := t.take j) (v := t.drop j) (by simpa using hd)),
        fun hd => hu (rootDead_prefix (u := t.take j) (v := t.drop j) (by simpa using hd))⟩
  · intro h
    cases hj : (extractedInstance c φ ψ p q).firstRej t with
    | some _ => simp
    | none =>
      have hn := ((extractedInstance c φ ψ p q).firstRej_eq_none_iff t).mp hj t.length le_rfl
      exact False.elim (hn ((extractedInstance_rej_iff p q t t.length).mpr (by simpa using h)))

/-- The spine `u` is safe if and only if `(q, u)` lies outside `leastClosure c φ`. -/
theorem extractedInstance_safe (u : List (Fin n)) :
    (extractedInstance c φ ψ p q).SafeFrom (extractedInstance c φ ψ p q).A.start u ↔
      (q.1, q.2, u) ∉ leastClosure c φ := by
  rw [leastClosure_membership, TwoWordInstance.safeFrom_iff]
  simp [extractedInstance, Automata.Q, LDFA.run_eq_runFrom]

/-- Extracted instances satisfy `ForcedHeads`: every proper prefix of a word reaching a head pair
is root-dead in `ψ` and therefore not rejected. -/
theorem extractedInstance_forcedHeads : (extractedInstance c φ ψ p q).ForcedHeads := by
  intro a b hab _ γ hγ i hi hr
  have hhead : (a ∩ b).Nonempty := by simpa [extractedInstance] using hab
  have hp : (Automata.P (signedSys c ψ) (.inl p.1, p.2) γ).Nonempty := by
    change Automata.P (signedSys c ψ) (.inl p.1, p.2) γ = b at hγ
    rw [hγ]
    exact hhead.mono Finset.inter_subset_right
  exact ((extractedInstance_rej_iff p q γ i).mp hr).2 (head_prefix_rootDead hp hi)

/-- Every target cut with a nonempty antecedent upper summary lies at or before `firstRej t`. -/
theorem extractedInstance_cut_le_firstRej {t : List (Fin n)} {e j : ℕ}
    (hj : (extractedInstance c φ ψ p q).firstRej t = some j) (he : e ≤ t.length)
    (hp : (Automata.P (signedSys c φ) p (t.take e)).Nonempty) : e ≤ j := by
  have ht := ((extractedInstance_rej_iff p q t j).mp
    (((extractedInstance c φ ψ p q).firstRej_eq_some_iff t j).mp hj).1).1
  by_contra hn
  have he' := P_eq_empty_of_not_unitDead ht (by omega : j < e) he
  simp [he'] at hp

/-- Events at `(s, e)` coincide with admitted cross comparisons: the cut bound `e ≤ firstRej t` is
automatic once `firstRej t` is defined. -/
theorem extractedInstance_event_at_iff {u t : List (Fin n)}
    (hJ : ((extractedInstance c φ ψ p q).firstRej t).isSome = true) (s e : ℕ) :
    (extractedInstance c φ ψ p q).Event u t s e ↔
      e ≤ t.length ∧ s ≤ u.length ∧ (t.drop e).IsPrefix (u.drop s) ∧
      (Automata.P (signedSys c φ) p (t.take e) ∩
        Automata.Q (signedSys c φ) q (u.take s)).Nonempty := by
  constructor
  · rintro ⟨⟨hs, he, hpre⟩, _, hg⟩
    exact ⟨he, hs, hpre, (extractedInstance_admit_iff p q u t s e).mp hg⟩
  · rintro ⟨he, hs, hpre, hg⟩
    refine ⟨⟨hs, he, hpre⟩, ?_, (extractedInstance_admit_iff p q u t s e).mpr hg⟩
    cases hj : (extractedInstance c φ ψ p q).firstRej t with
    | none => simp [hj] at hJ
    | some j => exact ⟨j, rfl, extractedInstance_cut_le_firstRej p q hj he
        (hg.mono Finset.inter_subset_left)⟩

/-- Existence of an event matches the cut-based antecedent derivation condition. -/
theorem extractedInstance_event_iff {u t : List (Fin n)}
    (hJ : ((extractedInstance c φ ψ p q).firstRej t).isSome = true) :
    (∃ s e, (extractedInstance c φ ψ p q).Event u t s e) ↔
      ∃ e ≤ t.length, ∃ s ≤ u.length, (t.drop e).IsPrefix (u.drop s) ∧
        (Automata.P (signedSys c φ) p (t.take e) ∩
          Automata.Q (signedSys c φ) q (u.take s)).Nonempty := by
  simp only [extractedInstance_event_at_iff p q hJ]
  exact ⟨fun ⟨s, e, he, hs, hpre, hg⟩ => ⟨e, he, s, hs, hpre, hg⟩,
    fun ⟨e, he, s, hs, hpre, hg⟩ => ⟨s, e, he, hs, hpre, hg⟩⟩

/-- Target self-events coincide with `SelfEvent c φ p t`. -/
theorem extractedInstance_selfEvent_at_iff {t : List (Fin n)}
    (hJ : ((extractedInstance c φ ψ p q).firstRej t).isSome = true) (i j : ℕ) :
    (extractedInstance c φ ψ p q).SelfEvent t i j ↔ SelfEvent c φ p t i j := by
  have hg := targetDFA_selfAdmit (c := c) (φ := φ) (ψ := ψ) p t i j
  constructor
  · rintro ⟨hij, ⟨_, hj, hpre⟩, _, hadm⟩
    exact ⟨hij, hj, hpre, hg.mp hadm⟩
  · rintro ⟨hij, hj, hpre, hadm⟩
    refine ⟨hij, ⟨by omega, hj, hpre⟩, ?_, hg.mpr hadm⟩
    have hp := (flip_inter_symm.mp hadm).mono Finset.inter_subset_left
    cases hk : (extractedInstance c φ ψ p q).firstRej t with
    | none => simp [hk] at hJ
    | some k => exact ⟨k, rfl, extractedInstance_cut_le_firstRej p q hk hj hp⟩

/-- Existence of a head event is equivalent to a pure consequent derivation from `(p, t)` to
`(q, u)`. -/
theorem extractedInstance_head (u t : List (Fin n)) :
    (extractedInstance c φ ψ p q).HasHeadEvent u t ↔
      Moves c ψ (.inl p.1, p.2, t) (.inl q.1, q.2, u) := by
  change _ ↔ Relation.ReflTransGen (Move c ψ) _ _
  rw [lowest_point_leaf]
  constructor
  · rintro ⟨s, hs, e, he, ⟨⟨_, _, h⟩, hg⟩⟩
    have hg' : (Automata.P (signedSys c ψ) (.inl p.1, p.2) (t.take e) ∩
        Automata.Q (signedSys c ψ) (.inl q.1, q.2) (u.take s)).Nonempty := by
      simpa only [extractedInstance, Automata.upper_atCut, Automata.lower_atCut,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_comm] using hg
    exact ⟨e, he, s, hs, h.symm, hg'⟩
  · rintro ⟨e, he, s, hs, h, hg⟩
    have hg' : ((extractedInstance c φ ψ p q).A'.atCut u s,
        (extractedInstance c φ ψ p q).B'.atCut t e) ∈ (extractedInstance c φ ψ p q).head := by
      simpa only [extractedInstance, Automata.upper_atCut, Automata.lower_atCut,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_comm] using hg
    exact ⟨s, hs, e, he, ⟨⟨hs, he, h.symm⟩, hg'⟩⟩

/-- Absence of events matches the negation of cut-based antecedent reachability. -/
theorem extractedInstance_no_events {u t : List (Fin n)}
    (hJ : ((extractedInstance c φ ψ p q).firstRej t).isSome = true) :
    (∀ s ≤ u.length, ∀ e ≤ t.length, ¬ (extractedInstance c φ ψ p q).Event u t s e) ↔
    ¬ ∃ e ≤ t.length, ∃ s ≤ u.length, (t.drop e).IsPrefix (u.drop s) ∧
      (Automata.P (signedSys c φ) p (t.take e) ∩
        Automata.Q (signedSys c φ) q (u.take s)).Nonempty := by
  rw [← extractedInstance_event_iff p q hJ]
  exact ⟨fun h ⟨s, e, he⟩ => h s he.cross.left_le e he.cross.right_le he,
    fun h s _ e _ he => h ⟨s, e, he⟩⟩

/-- Absence of target self-events matches absence of `SelfEvent` for the seed. -/
theorem extractedInstance_no_selfEvents {t : List (Fin n)}
    (hJ : ((extractedInstance c φ ψ p q).firstRej t).isSome = true) :
    (extractedInstance c φ ψ p q).NoSelfEvent t ↔ ¬ ∃ i j, SelfEvent c φ p t i j := by
  rw [TwoWordInstance.noSelfEvent_iff]
  simp only [extractedInstance_selfEvent_at_iff p q hJ, not_exists]

/-- For a satisfiable antecedent `φ` under condition (U), `(u, t)` is a hole of
`extractedInstance c φ ψ p q` if and only if `(p, t)` is live in `φ`, `ψ` derives `(q, u)` from
`(p, t)` by pure moves, and `(q, u) ∉ seedClosure c φ (p, t)`. -/
theorem extractedInstance_isHole_iff (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ)
    (u t : List (Fin n)) :
    (extractedInstance c φ ψ p q).IsHole u t ↔
      Live c φ (p.1, p.2, t) ∧
      Moves c ψ (.inl p.1, p.2, t) (.inl q.1, q.2, u) ∧
      (q.1, q.2, u) ∉ seedClosure c φ (p.1, p.2, t) := by
  classical
  have hlive := dead_iff_unit_or_self (sat_iff_leastClosure.mp hφ) (p := p) (u := t)
  constructor
  · rintro ⟨hs, hj, he, hh, hn⟩
    have ht := ((extractedInstance_firstRej_isSome p q t).mp hj).1
    have hns := (extractedInstance_no_selfEvents p q hj).mp hn
    have hl : Live c φ (p.1, p.2, t) := by
      by_contra hdead
      exact (hlive.mp hdead).elim ht hns
    refine ⟨hl, (extractedInstance_head p q u t).mp hh, ?_⟩
    rw [seedClosure_membership_of_live hl]
    exact not_or.mpr ⟨(extractedInstance_safe p q u).mp hs,
      (extractedInstance_no_events p q hj).mp he⟩
  · rintro ⟨hl, hh, hc⟩
    have ht : ¬ UnitDead c φ p t := fun h => unitDead_not_live h hl
    have hu : ¬ RootDead c ψ p t := fun h => (condU_iff.mp hU) p.1 p.2 t h hl
    have hj := (extractedInstance_firstRej_isSome p q t).mpr ⟨ht, hu⟩
    have hcl := not_or.mp (mt (seedClosure_membership_of_live hl).mpr hc)
    refine ⟨(extractedInstance_safe p q u).mpr hcl.1, hj,
      (extractedInstance_no_events p q hj).mpr hcl.2, (extractedInstance_head p q u t).mpr hh,
      (extractedInstance_no_selfEvents p q hj).mpr fun hs => (hlive.mpr (Or.inr hs)) hl⟩

/-- For a satisfiable antecedent under (U), condition (II) holds if and only if no extracted
instance admits a hole. -/
theorem condII_iff_no_holes (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ) :
    CondII c φ ψ ↔ ∀ p q, ¬ (extractedInstance c φ ψ p q).HasHole := by
  rw [condII_iff_moves]
  constructor
  · intro h p q ⟨u, t, hh⟩
    obtain ⟨hl, hm, hn⟩ := (extractedInstance_isHole_iff p q hφ hU u t).mp hh
    exact hn (h (p.1, p.2, t) (q.1, q.2, u) hl hm)
  · intro h ⟨p, s, t⟩ ⟨q, s', u⟩ hl hm
    by_contra hn
    exact h (p, s) (q, s') ⟨u, t, (extractedInstance_isHole_iff _ _ hφ hU u t).mpr ⟨hl, hm, hn⟩⟩

/-- Between satisfiable systems, existential entailment holds if and only if (I0) and (U) hold and
no extracted instance has a hole. -/
theorem existsEntailsT_iff_no_extracted_hole (hφ : ∃ ρ, SatT c ρ φ) (hψ : ∃ ρ, SatT c ρ ψ) :
    ExistsEntailsT c φ ψ ↔ CondI0 c φ ψ ∧ CondU c φ ψ ∧
      ∀ p q, ¬ (extractedInstance c φ ψ p q).HasHole := by
  rw [existsEntailsT_iff_conditions hφ hψ]
  exact ⟨fun ⟨hi, hu, hii⟩ => ⟨hi, hu, (condII_iff_no_holes hφ hu).mp hii⟩,
    fun ⟨hi, hu, hh⟩ => ⟨hi, hu, (condII_iff_no_holes hφ hu).mpr hh⟩⟩

end DeciENSSE.Core.Mixed
