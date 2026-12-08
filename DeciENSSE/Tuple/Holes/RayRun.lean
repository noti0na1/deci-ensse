import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import DeciENSSE.Tuple.Readers.Basic
import DeciENSSE.Tuple.Words.Basic

/-! # Runs along a ray

For a reader `M`, `rayState M q Ω a` denotes the state reached from `q` after reading the first
`a` letters of a ray `Ω`. At and beyond the onset of `Ω`, the infinite suffix after a cut depends
only on the cut modulo the period; thus the pair consisting of the state and the phase modulo the
period determines all subsequent states and the entire infinite suffix. By the pigeonhole principle
applied to these pairs, every cut `a` admits an equivalent cut `a' ≤ a` strictly below the
*horizon* `onset + N · period` (`rayHorizon`), where `N` is the number of states
(`exists_cut_below_rayHorizon`).

## Main declarations

- `rayState`, `rayState_add`, `rayState_loop`: states visited by a run along a ray.
- `rayHorizon`, `exists_cut_below_rayHorizon`: every cut has an equivalent cut below the horizon.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Words

variable {α S : Type} {k : ℕ}

variable (M : StructuralReader α S k)

/-- The state at cut `a` of the run starting at `q` along the ray `Ω`. -/
def rayState (q : S) (Ω : Ray α) (a : ℕ) : S := runFrom M.step q (streamPrefix Ω.stream a)

variable {M}

/-- The state at cut `x + t` is reached from the state at cut `x` by reading the next `t`
letters. -/
theorem rayState_add (q : S) (Ω : Ray α) (x t : ℕ) :
    rayState M q Ω (x + t) =
      runFrom M.step (rayState M q Ω x) (streamPrefix (fun i => Ω.stream (x + i)) t) := by
  simp only [rayState]
  rw [streamPrefix_add, runFrom_append]

/-- If cuts `x` and `x + d` reach the same state and `Ω` has period `d` from `x` onward, then
cuts `x + t` and `x + t + m * d` reach the same state for all `m` and `t`. -/
theorem rayState_loop (q : S) (Ω : Ray α) {x d : ℕ}
    (hxd : rayState M q Ω (x + d) = rayState M q Ω x)
    (hshift : ∀ s, Ω.stream (x + d + s) = Ω.stream (x + s)) :
    ∀ m t, rayState M q Ω (x + t + m * d) = rayState M q Ω (x + t) := by
  have hf : (fun i => Ω.stream (x + d + i)) = fun i => Ω.stream (x + i) := funext hshift
  have hloop (t : ℕ) : rayState M q Ω (x + d + t) = rayState M q Ω (x + t) := by
    rw [rayState_add q Ω (x + d) t, hxd, hf, ← rayState_add]
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [show x + t + (m + 1) * d = x + d + (t + m * d) by ring, hloop, ← Nat.add_assoc, ih]

variable [DecidableEq α] [Fintype S]

/-- The horizon `onset + N · period` of a ray for an `N`-state reader: every cut admits an
equivalent cut strictly below this bound (`exists_cut_below_rayHorizon`). -/
def rayHorizon (S : Type) [Fintype S] (Ω : Ray α) : ℕ := Ω.onset + Fintype.card S * Ω.period

/-- Every cut `a` of a ray admits a cut `a' ≤ a` strictly below `rayHorizon S Ω` with the same
automaton state and the same infinite suffix. -/
theorem exists_cut_below_rayHorizon (q : S) (Ω : Ray α) (a : ℕ) :
    ∃ a', a' ≤ a ∧ a' < rayHorizon S Ω ∧ rayState M q Ω a' = rayState M q Ω a ∧
      ∀ t, Ω.stream (a' + t) = Ω.stream (a + t) := by
  by_cases hlt : a < rayHorizon S Ω
  · exact ⟨a, le_rfl, hlt, rfl, fun _ => rfl⟩
  simp only [rayHorizon] at hlt ⊢
  have hν : 0 < Ω.period := Ray.period_pos
  -- Apply the pigeonhole principle to `(state, phase)` across `onset, …, onset + N · period`.
  let f : Fin (Fintype.card S * Ω.period + 1) → S × Fin Ω.period := fun m =>
    (rayState M q Ω (Ω.onset + m), ⟨m % Ω.period, Nat.mod_lt _ hν⟩)
  obtain ⟨m₁, m₂, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [Fintype.card_prod])
  wlog hltm : (m₁ : ℕ) < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm he.symm
      (lt_of_le_of_ne (not_lt.mp hltm) (Fin.val_ne_of_ne hne.symm))
  let x := Ω.onset + m₁
  let d := (m₂ : ℕ) - m₁
  have hd : 0 < d := by omega
  have hxd : x + d ≤ Ω.onset + Fintype.card S * Ω.period := by have := m₂.isLt; omega
  have hst : rayState M q Ω (x + d) = rayState M q Ω x := by
    have hs := congrArg Prod.fst he
    simpa only [f, x, d, show Ω.onset + m₁ + ((m₂ : ℕ) - m₁) = Ω.onset + m₂ by omega] using hs.symm
  have hp : (m₁ : ℕ) ≡ m₂ [MOD Ω.period] :=
    congrArg (fun z : S × Fin Ω.period => (z.2 : ℕ)) he
  obtain ⟨c, hc⟩ : Ω.period ∣ d := (Nat.modEq_iff_dvd' hltm.le).mp hp
  have hper : PeriodicFrom Ω.stream x Ω.period := Ω.periodicFrom_period.mono (by omega)
  have hshift (s : ℕ) : Ω.stream (x + d + s) = Ω.stream (x + s) := by
    rw [hc, show x + Ω.period * c + s = x + s + c * Ω.period by ring]
    exact hper.add_mul s c
  have hloop := rayState_loop q Ω hst hshift
  let r := (a - x) % d
  let q' := (a - x) / d
  have hdiv : r + d * q' = a - x := Nat.mod_add_div (a - x) d
  have hmodlt : r < d := Nat.mod_lt (a - x) hd
  refine ⟨x + r, by omega, by omega, ?_, fun t => ?_⟩
  · rw [← hloop q' r]
    congr 1
    rw [mul_comm q' d]
    omega
  · rw [Nat.add_assoc, ← hper.add_mul (r + t) (c * q')]
    congr 1
    rw [show x + (r + t) + c * q' * Ω.period = x + (r + Ω.period * c * q') + t by ring, ← hc]
    omega

end DeciENSSE.Tuple.Holes
