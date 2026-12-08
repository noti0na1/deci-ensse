import DeciENSSE.Core.Mixed.Unit.UnitReader

/-! # Holes of the structural unit reader

A *unit hole* for a signed visible variable `p` is a path `w` that is root-dead in `ψ`, is not
unit-dead in `φ`, and has no self-event in `φ`. The holes of `unitStructuralReader c φ ψ p` are
precisely the one-word tuples whose word is a unit hole (`unitStructuralReader_isHole_iff`), with
diagonal cut comparisons excluded automatically by `self_admit_ne`. When `φ` is satisfiable, unit
holes coincide with live counterexamples to condition (U) (`unitHole_iff_dead_live`,
`condU_iff_no_unitHole`).

## Main declarations

- `UnitHole`: word-level counterexample predicate for condition (U).
- `unitStructuralReader_isHole_iff`: equivalence with holes of `unitStructuralReader`.
- `unitHole_iff_dead_live`, `condU_iff_no_unitHole`: correspondence with condition (U) for
  satisfiable antecedents.
-/

namespace DeciENSSE.Core.Mixed

open Core Core.Full Core.Words

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- A unit hole for `p`: a path without antecedent unit-deadness, with consequent root-deadness,
and without any antecedent self-event. -/
def UnitHole (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))
    (p : X × Bool) (w : List (Fin n)) : Prop :=
  (¬ UnitDead c φ p w ∧ RootDead c ψ p w) ∧ ∀ i j, ¬ SelfEvent c φ p w i j

variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

/-- Prefix state of `unitStructuralReader` along any root-dead word. -/
theorem unitStructuralReader_runPrefix {p : X × Bool} {w : List (Fin n)} (h : RootDead c ψ p w)
    (W : Fin 1 → List (Fin n)) (hW : ∀ i, W i = w) (i : Fin 1) (a : ℕ) :
    (unitStructuralReader c φ ψ p).runPrefix W i a =
      some (unitEncode ((targetDFA c φ ψ p).run (w.take a))) := by
  have hd : RootDead c ψ p (w.take a) := by
    apply rootDead_prefix (v := w.drop a)
    rwa [List.take_append_drop]
  have h0 : i = 0 := Subsingleton.elim _ _
  subst h0
  rw [Tuple.Readers.Table.runPrefix, hW 0]
  exact unitStructuralReader_run_of_rootDead hd

/-- A one-word tuple is a hole of `unitStructuralReader c φ ψ p` if and only if its word is a unit
hole. -/
theorem unitStructuralReader_isHole_iff (p : X × Bool) (W : Fin 1 → List (Fin n)) :
    (unitStructuralReader c φ ψ p).IsHole W ↔ UnitHole c φ ψ p (W 0) := by
  set w := W 0 with hw
  have hW (i : Fin 1) : W i = w := by rw [hw, Subsingleton.elim i 0]
  constructor
  · rintro ⟨hel, hch⟩
    obtain ⟨hlive, hrej⟩ := hel 0
    have hd : RootDead c ψ p w := by
      by_contra hn
      apply hlive w.length (by rw [hW 0])
      rw [Tuple.Readers.Table.runPrefix, hW 0, List.take_length]
      exact unitStructuralReader_run_of_not_rootDead hn
    refine ⟨⟨?_, hd⟩, ?_⟩
    · rw [Tuple.Readers.Table.endState, unitStructuralReader_runPrefix hd W hW, hW 0,
        List.take_length] at hrej
      have hT : ¬ TargetUnitDead c φ ((targetDFA c φ ψ p).run w) := by
        simpa [unitStructuralReader] using hrej
      exact fun h => hT ((targetDFA_unitDead p w).mpr h)
    · rintro s e ⟨hse, he, hp, hg⟩
      have hmem := Tuple.Readers.Table.pair_mem_channel
        (T := (unitStructuralReader c φ ψ p).toTable) (W := W) (i := 0) (j := 0)
        (a := s) (b := e) (by rw [hW 0]; omega) (by rw [hW 0]; exact he)
        (by rw [hW 0]; exact hp)
      have hadm := hch 0 0 _ hmem
      rw [unitStructuralReader_runPrefix hd W hW, unitStructuralReader_runPrefix hd W hW] at hadm
      have hdisj : ¬ (((targetDFA c φ ψ p).run (w.take s)).1 ∩
          ((targetDFA c φ ψ p).run (w.take e)).1.map flipEmb).Nonempty := by
        simpa [unitStructuralReader] using hadm
      rw [(targetDFA_run p (w.take s)).1, (targetDFA_run p (w.take e)).1] at hdisj
      exact hdisj hg
  · rintro ⟨⟨hT, hd⟩, hn⟩
    refine ⟨fun i => ⟨fun a _ => ?_, ?_⟩, ?_⟩
    · rw [unitStructuralReader_runPrefix hd W hW]
      exact Option.some_ne_none _
    · rw [Tuple.Readers.Table.endState, unitStructuralReader_runPrefix hd W hW, hW i,
        List.take_length]
      have hT' : ¬ TargetUnitDead c φ ((targetDFA c φ ψ p).run w) :=
        fun h => hT ((targetDFA_unitDead p w).mp h)
      simpa [unitStructuralReader] using hT'
    · intro i j pq hpq
      obtain ⟨a, ha, b, hb, hp, rfl⟩ := Tuple.Readers.Table.mem_channel.mp hpq
      rw [hW i] at ha hp
      rw [hW j] at hb hp
      rw [unitStructuralReader_runPrefix hd W hW, unitStructuralReader_runPrefix hd W hW]
      have hab : a ≤ b := by
        have hlen := hp.length_le
        simp only [List.length_drop] at hlen
        omega
      have hrel : ¬ (((targetDFA c φ ψ p).run (w.take a)).1 ∩
          ((targetDFA c φ ψ p).run (w.take b)).1.map flipEmb).Nonempty := by
        rw [(targetDFA_run p (w.take a)).1, (targetDFA_run p (w.take b)).1]
        intro hg
        rcases Nat.lt_or_eq_of_le hab with hlt | rfl
        · exact hn a b ⟨hlt, hb, hp, hg⟩
        · exact self_admit_ne hg rfl
      simpa [unitStructuralReader] using hrel

/-- The constant tuple on `w` is a hole of `unitStructuralReader` if and only if `w` is a unit
hole. -/
theorem unitStructuralReader_isHole_const (p : X × Bool) (w : List (Fin n)) :
    (unitStructuralReader c φ ψ p).IsHole (fun _ => w) ↔ UnitHole c φ ψ p w :=
  unitStructuralReader_isHole_iff p (fun _ => w)

/-- For a satisfiable antecedent `φ`, unit holes coincide with live visible seeds that are
root-dead in `ψ`. -/
theorem unitHole_iff_dead_live (hφ : ∃ ρ, SatT c ρ φ) (p : X × Bool) (w : List (Fin n)) :
    UnitHole c φ ψ p w ↔ RootDead c ψ p w ∧ Live c φ (p.1, p.2, w) := by
  have key := dead_iff_unit_or_self (sat_iff_leastClosure.mp hφ) (p := p) (u := w)
  constructor
  · rintro ⟨⟨hd, hu⟩, hn⟩
    refine ⟨hu, ?_⟩
    by_contra hl
    rcases key.mp hl with ht | ⟨i, j, he⟩
    · exact hd ht
    · exact hn i j he
  · rintro ⟨hu, hl⟩
    exact ⟨⟨fun hd => unitDead_not_live hd hl, hu⟩,
      fun i j he => key.mpr (Or.inr ⟨i, j, he⟩) hl⟩

/-- For a satisfiable antecedent `φ`, condition (U) holds if and only if no signed visible variable
admits a unit hole. -/
theorem condU_iff_no_unitHole (hφ : ∃ ρ, SatT c ρ φ) :
    CondU c φ ψ ↔ ∀ p w, ¬ UnitHole c φ ψ p w := by
  rw [condU_iff]
  constructor
  · intro h p w hh
    obtain ⟨hu, hl⟩ := (unitHole_iff_dead_live hφ p w).mp hh
    exact h p.1 p.2 w hu hl
  · intro h x s u hu hl
    exact h (x, s) u ((unitHole_iff_dead_live hφ (x, s) u).mpr ⟨hu, hl⟩)

end DeciENSSE.Core.Mixed
