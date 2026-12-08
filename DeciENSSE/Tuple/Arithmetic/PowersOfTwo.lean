import Mathlib.Data.Nat.Basic
import Mathlib.Order.Monotone.Defs

/-! # Powers of two

This module defines the base-two exponential `exp2 x = 2 ^ x` on natural numbers together with the
elementary monotonicity, growth, product, power, and sum estimates used to simplify the small-hole
bounds to a single exponential.

## Main declarations

- `exp2`: the base-two exponential on `ℕ`.
- `exp2_strictMono`, `exp2_mono`, `succ_le_exp2`, `le_exp2`: monotonicity and linear lower bounds.
- `exp2_add`, `exp2_mul`, `exp2_add_le`: identities and absorption bounds for products, powers, and
  sums.
-/

namespace DeciENSSE.Tuple.Arithmetic

/-- The base-two exponential `2 ^ x` on natural numbers. -/
def exp2 (x : ℕ) : ℕ := 2 ^ x

/-- The base-two exponential is strictly increasing. -/
theorem exp2_strictMono : StrictMono exp2 :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

/-- The base-two exponential is monotone. -/
theorem exp2_mono : Monotone exp2 := exp2_strictMono.monotone

/-- Every natural number satisfies `x + 1 ≤ 2 ^ x`. -/
theorem succ_le_exp2 (x : ℕ) : x + 1 ≤ exp2 x := Nat.lt_two_pow_self

/-- Every natural number is bounded above by its base-two exponential. -/
theorem le_exp2 (x : ℕ) : x ≤ exp2 x := (Nat.le_succ x).trans (succ_le_exp2 x)

/-- Multiplying two powers of two adds their exponents. -/
theorem exp2_add (a b : ℕ) : exp2 (a + b) = exp2 a * exp2 b := Nat.pow_add 2 a b

/-- Raising a power of two to a power multiplies the exponents. -/
theorem exp2_mul (a b : ℕ) : exp2 (a * b) = exp2 a ^ b := Nat.pow_mul 2 a b

/-- The sum of two powers of two is bounded by a single power of two with one extra exponent
unit. -/
theorem exp2_add_le (a b : ℕ) : exp2 a + exp2 b ≤ exp2 (a + b + 1) := by
  have ha := exp2_mono (Nat.le_add_right a b)
  have hb := exp2_mono (Nat.le_add_left b a)
  rw [exp2_add (a + b) 1, show exp2 1 = 2 from rfl]
  omega

end DeciENSSE.Tuple.Arithmetic
