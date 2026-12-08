import DeciENSSE.Core.Mixed.Summaries.Membership
import DeciENSSE.Tuple.Readers.Basic

/-! # The unit reader as a one-coordinate structural reader

Condition (U) asks whether any live visible seed of `φ` is root-dead in `ψ`. To apply the
shortening library `DeciENSSE.Tuple`, we package `targetDFA c φ ψ p` as a one-coordinate
`Tuple.Readers.StructuralReader` with an absorbing dead sink `none`.

Note the intentional live/dead polarity inversion between Horn seeds and the structural reader:
a *counterexample* to (U) is a word `w` that **is** root-dead in `ψ` (`RootDead c ψ p w`), is
**not** unit-dead in `φ` (`¬ UnitDead c φ p w`), and has no self-event. Accordingly, inside
`unitStructuralReader`:

- a state stays *alive* (passes `unitGate`) while `TargetRootDead c ψ` holds, and enters the dead
  sink `none` as soon as `TargetRootDead` fails;
- a live state is *rejected* when `TargetUnitDead c φ` fails (meaning `φ` has no unit obstruction);
- a pair of live states is *admitted* when their antecedent upper summaries intersect after a sign
  flip (`targetSelfAdmit`).

Both structural reader laws hold on arbitrary target states via state-level versions of
`unitDead_prefix` and `P_eq_empty_of_not_unitDead`. Because `StructuralReader` lives in `Type`
while variable types are universe-polymorphic, states are numbered in `Fin (card (TargetState X Z))`
via `Fintype.equivFin` (used in proofs only).

## Main declarations

- `inter_forbiddenPredecessors_nonempty_of_pstep`, `targetUnitDead_step`,
  `targetDFA_step_fst_eq_empty`: state-level monotonicity laws.
- `UnitState`, `unitEncode`, `unitGate`: encoded state type and gating sink.
- `unitStructuralReader`: the one-coordinate structural reader for condition (U).
- `unitStructuralReader_run_of_rootDead`, `unitStructuralReader_run_of_not_rootDead`: run
  characterization.
-/

namespace DeciENSSE.Core.Mixed

open Core Core.Full Core.Words

variable {n : ℕ}

/-! ## State-level laws -/

section StateLevel

variable {V : Type*} [Fintype V] [DecidableEq V] {c : Fin n → Bool} {χ : List (LitT n V)}

/-- State-level `exists_forbiddenRoot_of_P_snoc_nonempty`: if one `pstep` produces a nonempty
summary, the input summary already meets `forbiddenPredecessors`. -/
theorem inter_forbiddenPredecessors_nonempty_of_pstep {S : Finset (V × Bool)} {b : Fin n}
    (h : (Automata.pstep (signedSys c χ) S b).Nonempty) :
    (S ∩ forbiddenPredecessors c χ).Nonempty := by
  obtain ⟨_, ha⟩ := h
  obtain ⟨r, hr, bs, hl, _⟩ := Automata.mem_pstep.mp ha
  have hp : (Automata.P (signedSys c χ) r ([] ++ [b])).Nonempty := by
    refine ⟨bs b, ?_⟩
    rw [Automata.P_snoc, Automata.mem_pstep]
    exact ⟨r, by simp [Automata.D_refl], bs, hl, Automata.D_refl _ _⟩
  obtain ⟨r', hr', hforb⟩ := exists_forbiddenRoot_of_P_snoc_nonempty hp
  refine ⟨r, Finset.mem_inter.mpr ⟨hr, mem_forbiddenPredecessors.mpr ⟨(r'.1, r'.2, []), hforb, ?_⟩⟩⟩
  simpa using hr'

/-- If a one-letter successor of `S` reaches a forbidden root, then so does `S`. -/
theorem reachesForbidden_of_pstep {S : Finset (V × Bool)} {b : Fin n}
    (h : ReachesForbidden c χ (Automata.pstep (signedSys c χ) S b)) : ReachesForbidden c χ S := by
  rw [reachesForbidden_iff] at h ⊢
  obtain ⟨z, hz⟩ := h
  exact ⟨b :: z, hz⟩

/-- If a one-letter successor of `S` reaches a flipped fact conflict, then so does `S`. -/
theorem reachesFactConflict_of_pstep {S : Finset (V × Bool)} {b : Fin n}
    (h : ReachesFactConflict c χ (Automata.pstep (signedSys c χ) S b)) :
    ReachesFactConflict c χ S := by
  rw [reachesFactConflict_iff] at h ⊢
  obtain ⟨z, hz⟩ := h
  exact ⟨b :: z, hz⟩

/-- If a one-letter successor of `S` satisfies `MeetsFlippedFacts`, then `S` reaches a fact
conflict. -/
theorem reachesFactConflict_of_meetsFlippedFacts_pstep {S : Finset (V × Bool)} {b : Fin n}
    (h : MeetsFlippedFacts c χ (Automata.pstep (signedSys c χ) S b)) :
    ReachesFactConflict c χ S :=
  (reachesFactConflict_iff c χ S).mpr ⟨[b], h⟩

end StateLevel

/-- No state is self-admitted with a state whose antecedent upper summary is empty. -/
theorem not_selfAdmit_of_fst_eq_empty {X Z : Type*} [DecidableEq X] (S T : TargetState X Z)
    (h : T.1 = ∅) : ¬ (S.1 ∩ T.1.map flipEmb).Nonempty := by
  simp [h]

/-! ## The one-coordinate structural unit reader -/

section UnitReader

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- State-level `unitDead_prefix`: antecedent unit-deadness of a successor descends to the
predecessor state. -/
theorem targetUnitDead_step (p : X × Bool) (S : TargetState X Z) (b : Fin n)
    (h : TargetUnitDead c φ ((targetDFA c φ ψ p).step S b)) : TargetUnitDead c φ S := by
  rcases h with h | h | h
  · change (S.2.1 ||
      decide (MeetsFlippedFacts c φ (Automata.pstep (signedSys c φ) S.1 b))) = true at h
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (reachesFactConflict_of_meetsFlippedFacts_pstep h))
  · exact Or.inr (Or.inl (reachesForbidden_of_pstep h))
  · exact Or.inr (Or.inr (reachesFactConflict_of_pstep h))

/-- State-level `P_eq_empty_of_not_unitDead`: from any state without antecedent unit-deadness,
every transition empties the antecedent upper summary. -/
theorem targetDFA_step_fst_eq_empty (p : X × Bool) (S : TargetState X Z) (b : Fin n)
    (h : ¬ TargetUnitDead c φ S) : ((targetDFA c φ ψ p).step S b).1 = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro hne
  exact h (Or.inr (Or.inl ((reachesForbidden_iff c φ S.1).mpr
    ⟨[], inter_forbiddenPredecessors_nonempty_of_pstep hne⟩)))

/-- State type of the structural unit reader: encoded target states plus the dead sink `none`. -/
abbrev UnitState (X Z : Type*) [Fintype X] [Fintype Z] : Type :=
  Option (Fin (Fintype.card (TargetState X Z)))

/-- Enumeration of `TargetState X Z` in `Type` for `DeciENSSE.Tuple` (used in proofs only). -/
noncomputable def unitEncode : TargetState X Z ≃ Fin (Fintype.card (TargetState X Z)) :=
  Fintype.equivFin _

/-- Gate sending a target state into `UnitState`: alive if and only if `TargetRootDead c ψ`
holds. -/
noncomputable def unitGate (S : TargetState X Z) : UnitState X Z :=
  if TargetRootDead c ψ S then some (unitEncode S) else none

variable {c ψ} in
/-- A state satisfying `TargetRootDead` passes the gate. -/
theorem unitGate_of_rootDead {S : TargetState X Z} (h : TargetRootDead c ψ S) :
    unitGate c ψ S = some (unitEncode S) := ite_eq_left h

variable {c ψ} in
/-- A state failing `TargetRootDead` enters the dead sink `none`. -/
theorem unitGate_of_not_rootDead {S : TargetState X Z} (h : ¬ TargetRootDead c ψ S) :
    unitGate c ψ S = none := ite_eq_right h

variable {c ψ} in
/-- Any state passing the gate satisfies `TargetRootDead`. -/
theorem rootDead_of_unitGate_ne_none {S : TargetState X Z} (h : unitGate c ψ S ≠ none) :
    TargetRootDead c ψ S := by
  by_contra hn
  exact h (unitGate_of_not_rootDead hn)

/-- The unit reader packaged as a one-coordinate `Tuple.Readers.StructuralReader`. -/
noncomputable def unitStructuralReader (p : X × Bool) :
    Tuple.Readers.StructuralReader (Fin n) (UnitState X Z) 1 where
  step q a := q.bind fun i => unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm i) a)
  start _ := unitGate c ψ (targetDFA c φ ψ p).start
  dead := none
  rejected q := q.elim false fun i => decide (¬ TargetUnitDead c φ (unitEncode.symm i))
  admitted q r := q.elim false fun i => r.elim false fun j =>
    decide (((unitEncode.symm i).1 ∩ (unitEncode.symm j).1.map flipEmb).Nonempty)
  step_dead _ := rfl
  rejected_dead := rfl
  rejected_step := by
    rintro (_ | i) a hq hlive
    · simp at hq
    · have hT : ¬ TargetUnitDead c φ (unitEncode.symm i) := by simpa using hq
      change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm i) a) ≠ none at hlive
      change Option.elim (unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm i) a))
        false _ = true
      rw [unitGate_of_rootDead (rootDead_of_unitGate_ne_none hlive)]
      simpa using fun h => hT (targetUnitDead_step c φ ψ p _ a h)
  not_admitted_step_of_rejected := by
    rintro q (_ | i) a hq hlive
    · simp at hq
    · have hT : ¬ TargetUnitDead c φ (unitEncode.symm i) := by simpa using hq
      change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm i) a) ≠ none at hlive
      change Option.elim q false (fun i' => Option.elim
        (unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm i) a)) false _) = false
      rw [unitGate_of_rootDead (rootDead_of_unitGate_ne_none hlive)]
      rcases q with _ | i'
      · rfl
      · simpa using not_selfAdmit_of_fst_eq_empty _ _
          (targetDFA_step_fst_eq_empty c φ ψ p (unitEncode.symm i) a hT)

variable {c φ ψ}

/-- On root-dead words, `unitStructuralReader` tracks `targetDFA`; on all other words, it dies. -/
theorem unitStructuralReader_run (p : X × Bool) (w : List (Fin n)) :
    (RootDead c ψ p w →
      Tuple.runFrom (unitStructuralReader c φ ψ p).step
          ((unitStructuralReader c φ ψ p).start 0) w =
        some (unitEncode ((targetDFA c φ ψ p).run w))) ∧
    (¬ RootDead c ψ p w →
      Tuple.runFrom (unitStructuralReader c φ ψ p).step
          ((unitStructuralReader c φ ψ p).start 0) w =
        none) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hd : TargetRootDead c ψ (targetDFA c φ ψ p).start ↔ RootDead c ψ p [] :=
      targetDFA_rootDead (φ := φ) p []
    exact ⟨fun h => unitGate_of_rootDead (hd.mpr h),
      fun h => unitGate_of_not_rootDead (fun h' => h (hd.mp h'))⟩
  | append_singleton u b ih =>
    have hs := (targetDFA c φ ψ p).run_snoc u b
    have hd : TargetRootDead c ψ ((targetDFA c φ ψ p).step ((targetDFA c φ ψ p).run u) b) ↔
        RootDead c ψ p (u ++ [b]) := hs ▸ targetDFA_rootDead (φ := φ) p (u ++ [b])
    rw [Tuple.runFrom_snoc]
    constructor
    · intro h
      rw [ih.1 (rootDead_prefix h), hs]
      change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm (unitEncode _)) b) = _
      rw [Equiv.symm_apply_apply]
      exact unitGate_of_rootDead (hd.mpr h)
    · intro h
      by_cases hu : RootDead c ψ p u
      · rw [ih.1 hu]
        change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm (unitEncode _)) b) = _
        rw [Equiv.symm_apply_apply]
        exact unitGate_of_not_rootDead (fun h' => h (hd.mp h'))
      · rw [ih.2 hu]
        rfl

/-- Run of `unitStructuralReader` on a word satisfying `RootDead c ψ p`. -/
theorem unitStructuralReader_run_of_rootDead {p : X × Bool} {w : List (Fin n)}
    (h : RootDead c ψ p w) :
    Tuple.runFrom (unitStructuralReader c φ ψ p).step
        ((unitStructuralReader c φ ψ p).start 0) w =
      some (unitEncode ((targetDFA c φ ψ p).run w)) :=
  (unitStructuralReader_run p w).1 h

/-- Run of `unitStructuralReader` on a word failing `RootDead c ψ p`. -/
theorem unitStructuralReader_run_of_not_rootDead {p : X × Bool} {w : List (Fin n)}
    (h : ¬ RootDead c ψ p w) :
    Tuple.runFrom (unitStructuralReader c φ ψ p).step
        ((unitStructuralReader c φ ψ p).start 0) w =
      none :=
  (unitStructuralReader_run p w).2 h

end UnitReader

end DeciENSSE.Core.Mixed
