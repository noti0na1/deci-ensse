import Mathlib.Tactic.Ring
import DeciENSSE.Core.Mixed.Unit.UnitHole
import DeciENSSE.Core.Mixed.Unit.UnitDepth
import DeciENSSE.Tuple.Holes.Shortening

/-! # A singly exponential bound for condition (U)

Instantiating the parameterized shortening theorem (`Tuple.Holes.exists_short_hole`) on
`unitStructuralReader` with `v` visible and `h` hidden variables uses

```text
N = 2^(4v+2h+1) + 1,   K = 2^((2v)² + 2v + (2(v+h))²) + 1,   C = 2(v+h)
```

(`card_unitState`, `unit_actionBound`, `unit_stopped_depth`), bounding a shortest unit hole by
`unitBound v h = lengthBound 1 N K C`. Tracking the state and action exponents separately yields
the quartic closed form `unitBound v h ≤ 2^(2^11 * (v + h + 1)^4)` (`unitBound_le_quartic`). For a
satisfiable antecedent, searching words up to `unitBound |X| |Z|` decides condition (U)
(`decideCondU`).

## Main declarations

- `card_targetState`, `card_unitState`: cardinalities of `TargetState` and `UnitState`.
- `unitBound`, `exists_short_unitHole`: singly exponential length bound for unit holes.
- `lengthBound_one_le`, `unitBound_le_quartic`: quartic closed-form upper bound.
- `not_condU_iff_short`: bounded counterexample characterization for condition (U).
- `UnitHoleTest`, `decideUnitHoleAt`, `decideUnitHole`, `decideCondU`, `decideCondU_correct`:
  computable decision procedure for condition (U).
-/

namespace DeciENSSE.Core.Mixed

open Core Core.Full Core.Words

variable {n : ℕ}

/-! ## State counts and length bound -/

/-- `TargetState X Z` has `2 ^ (4 * |X| + 2 * |Z| + 1)` states. -/
theorem card_targetState (X Z : Type*) [Fintype X] [Fintype Z] :
    Fintype.card (TargetState X Z) = 2 ^ (4 * Fintype.card X + 2 * Fintype.card Z + 1) := by
  change Fintype.card (Finset (X × Bool) × Bool × Finset ((X ⊕ Z) × Bool)) = _
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, Fintype.card_sum]
  rw [← pow_succ', ← pow_add]
  congr 1
  ring

/-- `UnitState X Z` has `2 ^ (4 * |X| + 2 * |Z| + 1) + 1` states (including the dead sink). -/
theorem card_unitState {X Z : Type*} [Fintype X] [Fintype Z] :
    Fintype.card (UnitState X Z) = 2 ^ (4 * Fintype.card X + 2 * Fintype.card Z + 1) + 1 := by
  rw [Fintype.card_option, Fintype.card_fin, card_targetState]

/-- Length bound for a shortest unit hole with `v` visible and `h` hidden variables, independent of
arity. -/
def unitBound (v h : ℕ) : ℕ :=
  Tuple.Holes.lengthBound 1 (2 ^ (4 * v + 2 * h + 1) + 1) (unitActionCount v h) (2 * (v + h))

section Quartic

open Tuple.Arithmetic Tuple.Holes

private theorem log_add {x y a b : ℕ} (hx : x ≤ exp2 a) (hy : y ≤ exp2 b) :
    x + y ≤ exp2 (a + b + 1) := (Nat.add_le_add hx hy).trans (exp2_add_le a b)

private theorem log_mul {x y a b : ℕ} (hx : x ≤ exp2 a) (hy : y ≤ exp2 b) :
    x * y ≤ exp2 (a + b) := by
  rw [exp2_add]
  exact Nat.mul_le_mul hx hy

private theorem log_pow {x t a : ℕ} (hx : x ≤ exp2 a) : x ^ t ≤ exp2 (a * t) := by
  rw [exp2_mul]
  exact Nat.pow_le_pow_left hx t

/-- For `N ≤ 2^n` states, `K ≤ 2^κ` word actions, and stopped depth `C`, the base-2 exponent of
`lengthBound 1 N K C` is linear in `κ` and bilinear in `(n, C)` times `(C + 2)²`. -/
theorem lengthBound_one_le {N K C n κ : ℕ} (hn : N ≤ exp2 n) (hK : K ≤ exp2 κ) :
    lengthBound 1 N K C ≤
      exp2 (4 * ((4 * n * C + 9 * n + 36 * C + κ + 77) * (C + 2) ^ 2) + 2 * n +
        3 * ((n + 5) * (C + 1)) + 9) := by
  have one : 1 ≤ exp2 0 := le_refl _
  have two : 2 ≤ exp2 1 := le_refl _
  have three : 3 ≤ exp2 2 := by decide
  have four : 4 ≤ exp2 2 := le_refl _
  have period : periodBound 1 N C ≤ exp2 _ :=
    log_pow (log_mul (log_mul two (log_add one two)) (log_add hn two))
  have buffer : bufferBound 1 N C ≤ exp2 _ :=
    log_add (log_mul (log_add (log_add (le_exp2 C) hn) three) period) four
  have monitor : monitorBound 1 N C ≤ exp2 _ :=
    log_add one (log_mul one (log_pow (log_add buffer two)))
  have states := log_mul monitor hn
  have actions := log_mul monitor (log_add hK one)
  have growth := log_pow (t := C + 1) (log_pow (t := 3) (log_add (log_mul two one) three))
  have base :=
    log_add (log_add (log_mul two (log_mul (log_add (log_add actions states) one) growth)) one) two
  have stem : stemBound 1 N K C ≤ exp2 _ := log_mul one (log_pow base)
  have horizon : horizonBound 1 N K C ≤ exp2 _ :=
    log_add (log_add stem (log_mul hn period)) one
  apply (log_mul one (log_add (log_add (log_add (log_add (log_mul one horizon) horizon) stem)
    (log_mul two period)) stem)).trans
  apply exp2_mono
  ring_nf
  omega

/-- Quartic closed-form upper bound: `unitBound v h ≤ 2 ^ (2 ^ 11 * (v + h + 1) ^ 4)`. -/
theorem unitBound_le_quartic (v h : ℕ) : unitBound v h ≤ 2 ^ (2 ^ 11 * (v + h + 1) ^ 4) := by
  have hN : 2 ^ (4 * v + 2 * h + 1) + 1 ≤ exp2 (4 * v + 2 * h + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hK : unitActionCount v h ≤ exp2 ((2 * v) ^ 2 + 2 * v + (2 * (v + h)) ^ 2 + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  refine (lengthBound_one_le hN hK).trans (exp2_mono ?_)
  ring_nf
  omega

end Quartic

/-! ## Short unit holes and decision procedure for condition (U) -/

section Decider

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- Every signed visible variable admitting a unit hole admits one of length at most
`unitBound |X| |Z|` (with no satisfiability assumption). -/
theorem exists_short_unitHole (p : X × Bool) (h : ∃ w, UnitHole c φ ψ p w) :
    ∃ w, UnitHole c φ ψ p w ∧ w.length ≤ unitBound (Fintype.card X) (Fintype.card Z) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨W, hW, hlen⟩ := Tuple.Holes.exists_short_hole (unitStructuralReader c φ ψ p)
    (unit_actionBound c φ ψ p) (fun hW hF x => unit_stopped_depth p hW hF x)
    ⟨fun _ => w, (unitStructuralReader_isHole_const p w).mpr hw⟩
  refine ⟨W 0, (unitStructuralReader_isHole_iff p W).mp hW, ?_⟩
  have hb := (Tuple.Readers.length_le_totalLength W 0).trans hlen
  rw [card_unitState] at hb
  exact hb

/-- For a satisfiable antecedent `φ`, condition (U) fails if and only if some signed visible
variable `p` and path `w` of length at most `unitBound |X| |Z|` is live in `φ` and root-dead in
`ψ`. -/
theorem not_condU_iff_short (hφ : ∃ ρ, SatT c ρ φ) :
    ¬ CondU c φ ψ ↔ ∃ p : X × Bool, ∃ w : List (Fin n),
      w.length ≤ unitBound (Fintype.card X) (Fintype.card Z) ∧
        Live c φ (p.1, p.2, w) ∧ RootDead c ψ p w := by
  rw [condU_iff_no_unitHole hφ]
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨p, w, hw⟩
    obtain ⟨w', hw', hlen⟩ := exists_short_unitHole c φ ψ p ⟨w, hw⟩
    obtain ⟨hu, hl⟩ := (unitHole_iff_dead_live hφ p w').mp hw'
    exact ⟨p, w', hlen, hl, hu⟩
  · rintro ⟨p, w, -, hl, hu⟩
    exact ⟨p, w, (unitHole_iff_dead_live hφ p w).mpr ⟨hu, hl⟩⟩

/-- Decidable bounded formulation of `UnitHole` evaluated on runs of `targetDFA`. -/
def UnitHoleTest (p : X × Bool) (w : List (Fin n)) : Prop :=
  (¬ TargetUnitDead c φ ((targetDFA c φ ψ p).run w) ∧
      TargetRootDead c ψ ((targetDFA c φ ψ p).run w)) ∧
    ∀ s ≤ w.length, ∀ e ≤ w.length, s < e →
      w.drop e <+: w.drop s →
      ¬ (((targetDFA c φ ψ p).run (w.take s)).1 ∩
        ((targetDFA c φ ψ p).run (w.take e)).1.map flipEmb).Nonempty

/-- `UnitHoleTest` is decidable. -/
instance instDecidableUnitHoleTest (p : X × Bool) (w : List (Fin n)) :
    Decidable (UnitHoleTest c φ ψ p w) :=
  inferInstanceAs
    (Decidable
      ((¬ TargetUnitDead c φ ((targetDFA c φ ψ p).run w) ∧
          TargetRootDead c ψ ((targetDFA c φ ψ p).run w)) ∧
        ∀ s ≤ w.length, ∀ e ≤ w.length, s < e →
          w.drop e <+: w.drop s →
          ¬ (((targetDFA c φ ψ p).run (w.take s)).1 ∩
            ((targetDFA c φ ψ p).run (w.take e)).1.map flipEmb).Nonempty))

/-- `UnitHoleTest` is equivalent to `UnitHole`. -/
theorem unitHoleTest_iff (p : X × Bool) (w : List (Fin n)) :
    UnitHoleTest c φ ψ p w ↔ UnitHole c φ ψ p w := by
  unfold UnitHoleTest UnitHole
  rw [targetDFA_unitDead, targetDFA_rootDead]
  refine and_congr_right fun _ => ⟨fun h i j hij => ?_, fun h s _ e he hse hp hg => ?_⟩
  · obtain ⟨hlt, hj, hp, hg⟩ := hij
    refine h i (by omega) j hj hlt hp ?_
    rwa [(targetDFA_run p (w.take i)).1, (targetDFA_run p (w.take j)).1]
  · rw [(targetDFA_run p (w.take s)).1, (targetDFA_run p (w.take e)).1] at hg
    exact h s e ⟨hse, he, hp, hg⟩

/-- Decidability of `UnitHole` on a fixed path. -/
def decideUnitHoleAt (p : X × Bool) (w : List (Fin n)) : Decidable (UnitHole c φ ψ p w) :=
  decidable_of_iff _ (unitHoleTest_iff c φ ψ p w)

/-- Existence of a unit hole is equivalent to existence within `unitBound |X| |Z|`. -/
theorem unitHole_iff_bounded (p : X × Bool) :
    (∃ w ∈ wordsUpTo (α := Fin n) (unitBound (Fintype.card X) (Fintype.card Z)),
        UnitHole c φ ψ p w) ↔ ∃ w, UnitHole c φ ψ p w := by
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · intro h
    obtain ⟨w, hw, hlen⟩ := exists_short_unitHole c φ ψ p h
    exact ⟨w, (mem_wordsUpTo w _).mpr hlen, hw⟩

/-- Executable finite search for a unit hole within `unitBound |X| |Z|`. -/
def decideUnitHole (p : X × Bool) : Decidable (∃ w, UnitHole c φ ψ p w) :=
  letI (w : List (Fin n)) := decideUnitHoleAt c φ ψ p w
  decidable_of_iff _ (unitHole_iff_bounded c φ ψ p)

/-- Executable decision procedure for condition (U), requiring only satisfiability of `φ`. -/
def decideCondU (hφ : ∃ ρ, SatT c ρ φ) : Decidable (CondU c φ ψ) := by
  letI (p : X × Bool) := decideUnitHole c φ ψ p
  apply decidable_of_iff (∀ p, ¬ ∃ w, UnitHole c φ ψ p w)
  simpa only [not_exists] using (condU_iff_no_unitHole hφ).symm

/-- `decideCondU` returns `true` if and only if condition (U) holds. -/
theorem decideCondU_correct (hφ : ∃ ρ, SatT c ρ φ) :
    @decide (CondU c φ ψ) (decideCondU c φ ψ hφ) = true ↔ CondU c φ ψ :=
  @decide_eq_true_iff _ (decideCondU c φ ψ hφ)

end Decider

end DeciENSSE.Core.Mixed
