import Mathlib.Tactic.Ring
import DeciENSSE.Tuple.Arithmetic.PowersOfTwo
import DeciENSSE.Tuple.Holes.Trie.Refinement

/-! # Length bound of the small-hole theorem

The small-hole proof composes six explicit bounds parameterized by the number `k` of coordinates,
the number `N` of states, an upper bound `K` on the transition monoid size (word actions), and an
upper bound `C` on the stopped depth: the ray period bound (`periodBound`), the periodic buffer
length (`bufferBound`), the suffix-monitor state factor (`monitorBound`), the shortened word and
stem bound (`stemBound`), the shortened ray horizon (`horizonBound`), and the final hole length
bound (`lengthBound`). Each stage is polynomial in the preceding quantities with `C` in the
exponent, so `log₂ (lengthBound k N K C)` is polynomial in `k`, `C`, `log₂ N`, and `log₂ K`
(`lengthBound_le_exp2_of_logs`).

## Main declarations

- `periodBound`, `bufferBound`, `monitorBound`, `stemBound`, `horizonBound`: intermediate bounds.
- `lengthBound`: total length bound for a shortest hole.
- `lengthBound_le_exp2_of_logs`, `lengthBound_le_exp2`, `lengthBound_le_exp2_compiled`:
  singly exponential upper bounds in general and for compiled readers.
-/

namespace DeciENSSE.Tuple.Holes

open Arithmetic

/-- Upper bound `(2(k + 2)(N + 2)) ^ (C + 1)` on the ray periods. -/
def periodBound (k N C : ℕ) : ℕ := (2 * (k + 2) * (N + 2)) ^ (C + 1)

/-- Length of the periodic buffer retained after each stem, exceeding `N + C + 1` periods. -/
def bufferBound (k N C : ℕ) : ℕ := (C + N + 3) * periodBound k N C + 4

/-- Upper bound on the dictionary size factor of the suffix monitor watching the buffers. -/
def monitorBound (k N C : ℕ) : ℕ := 1 + k * (bufferBound k N C + 2) ^ 2

/-- Upper bound on the length of every shortened stopped word and stem produced by trie descent on
the suffix monitor. -/
def stemBound (k N K C : ℕ) : ℕ :=
  let m := monitorBound k N C
  Trie.finiteBound k (m * N) (m * (K + 1)) (C + 1)

/-- Upper bound `stemBound + N * periodBound + 1` on the horizons of the shortened rays. -/
def horizonBound (k N K C : ℕ) : ℕ := stemBound k N K C + N * periodBound k N C + 1

/-- Upper bound on the total length of a shortest hole, matching `PeriodicModel.exists_truncation`
applied to the shortened periodic model. -/
def lengthBound (k N K C : ℕ) : ℕ :=
  let D := periodBound k N C
  let s := stemBound k N K C
  let H := horizonBound k N K C
  k * (k * H + H + s + 2 * D + s)

/-- Base-2 exponents add (plus one) under addition. -/
private theorem log_add {x y a b : ℕ} (hx : x ≤ exp2 a) (hy : y ≤ exp2 b) :
    x + y ≤ exp2 (a + b + 1) := (Nat.add_le_add hx hy).trans (exp2_add_le a b)

/-- Base-2 exponents add under multiplication. -/
private theorem log_mul {x y a b : ℕ} (hx : x ≤ exp2 a) (hy : y ≤ exp2 b) :
    x * y ≤ exp2 (a + b) := by rw [exp2_add]; exact Nat.mul_le_mul hx hy

/-- Base-2 exponents multiply under exponentiation. -/
private theorem log_pow {x t a u : ℕ} (hx : x ≤ exp2 a) (ht : t ≤ u) :
    x ^ t ≤ exp2 (a * u) := by
  rw [exp2_mul]
  exact (Nat.pow_le_pow_left hx t).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) ht)

/-- If `k`, `C`, `log₂ N`, and `log₂ K` are at most `a`, then `lengthBound k N K C` is at most
`2 ^ ((a + 16) ^ 5)`. -/
theorem lengthBound_le_exp2_of_logs {k N K C a : ℕ} (hk : k ≤ a) (hc : C ≤ a)
    (hn : N ≤ exp2 a) (hK : K ≤ exp2 a) : lengthBound k N K C ≤ exp2 ((a + 16) ^ 5) := by
  have kl := hk.trans (le_exp2 a)
  have cl := hc.trans (le_exp2 a)
  have one : 1 ≤ exp2 0 := by decide
  have two : 2 ≤ exp2 1 := by decide
  have three : 3 ≤ exp2 2 := by decide
  have four : 4 ≤ exp2 2 := by decide
  have period : periodBound k N C ≤ exp2 _ :=
    log_pow (log_mul (log_mul two (log_add kl two)) (log_add hn two)) (Nat.add_le_add_right hc 1)
  have buffer : bufferBound k N C ≤ exp2 _ :=
    log_add (log_mul (log_add (log_add cl hn) three) period) four
  have monitor : monitorBound k N C ≤ exp2 _ :=
    log_add one (log_mul kl (log_pow (log_add buffer two) (le_refl 2)))
  have states := log_mul monitor hn
  have actions := log_mul monitor (log_add hK one)
  have growth := log_pow (log_pow (log_add (log_mul two kl) three) (le_refl 3))
    (Nat.add_le_add_right hc 1)
  have base :=
    log_add (log_add (log_mul two (log_mul (log_add (log_add actions states) one) growth)) kl) two
  have stem : stemBound k N K C ≤ exp2 _ := log_mul kl (log_pow base
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hc 1) 1) 2))
  have horizon : horizonBound k N K C ≤ exp2 _ := log_add (log_add stem (log_mul hn period)) one
  apply (log_mul kl (log_add (log_add (log_add (log_add (log_mul kl horizon) horizon) stem)
    (log_mul two period)) stem)).trans
  apply exp2_mono
  ring_nf
  omega

/-- Lifting a quadratic parameter bound `a = (d + 2) ^ 2` to `2 ^ ((d + 16) ^ 10)`. -/
private theorem lengthBound_le_exp2_of_dim {d k N K C : ℕ}
    (hk : k ≤ (d + 2) ^ 2) (hC : C ≤ (d + 2) ^ 2)
    (hN : N ≤ exp2 ((d + 2) ^ 2)) (hK : K ≤ exp2 ((d + 2) ^ 2)) :
    lengthBound k N K C ≤ exp2 ((d + 16) ^ 10) := by
  refine (lengthBound_le_exp2_of_logs hk hC hN hK).trans (exp2_mono ?_)
  rw [show 10 = 2 * 5 by decide, pow_mul]
  apply Nat.pow_le_pow_left _ 5
  ring_nf
  omega

/-- For an arbitrary `N`-state reader with `k` coordinates (so `K = N ^ N` and `C = (N + 1) * k`),
`lengthBound` is at most `2 ^ ((k + N + 16) ^ 10)`. -/
theorem lengthBound_le_exp2 (k N : ℕ) :
    lengthBound k N (N ^ N) ((N + 1) * k) ≤ exp2 ((k + N + 16) ^ 10) :=
  lengthBound_le_exp2_of_dim (d := k + N) (by ring_nf; omega) (by ring_nf; omega)
    ((le_exp2 N).trans (exp2_mono (by ring_nf; omega)))
    ((log_pow (le_exp2 N) (le_refl N)).trans (exp2_mono (by ring_nf; omega)))

/-- For a compiled reader over `v` variables and `k` queries (`N ≤ 2 ^ (4v) + 1`,
`K ≤ 2 ^ ((4v + 1) * 4v)`, and `C ≤ (4v + 1) * k`), `lengthBound` is at most
`2 ^ ((4v + k + 16) ^ 10)`. -/
theorem lengthBound_le_exp2_compiled (v k N K C : ℕ)
    (hN : N ≤ 2 ^ (4 * v) + 1) (hK : K ≤ 2 ^ ((4 * v + 1) * (4 * v)))
    (hC : C ≤ (4 * v + 1) * k) :
    lengthBound k N K C ≤ exp2 ((4 * v + k + 16) ^ 10) := by
  have hn := log_add (Nat.le_refl (exp2 (4 * v))) (by decide : 1 ≤ exp2 0)
  exact lengthBound_le_exp2_of_dim (d := 4 * v + k) (by ring_nf; omega)
    (hC.trans (by ring_nf; omega))
    ((hN.trans hn).trans (exp2_mono (by ring_nf; omega)))
    (hK.trans (exp2_mono (by ring_nf; omega)))

end DeciENSSE.Tuple.Holes
