import Mathlib.Data.List.PeriodicityLemma

/-! # Powers of a word

The power `pow μ n` concatenates `n` copies of a finite word `μ`. It has period `|μ|` in the sense
of Mathlib's `List.HasPeriod` (`hasPeriod_pow`), so its letter at index `i` is the letter of `μ` at
index `i mod |μ|` (`getElem?_pow`). Repeating the loop of a ray produces its finite prefixes.

## Main declarations

- `pow`: the `n`-fold concatenation of a finite word.
- `hasPeriod_pow`, `getElem?_pow`: periodicity and modular indexing of word powers.
-/

namespace DeciENSSE.Tuple.Words

variable {α : Type*}

/-- The `n`-fold power `μ ^ n`: concatenation of `n` copies of `μ`. -/
def pow (μ : List α) : ℕ → List α
  | 0 => []
  | n + 1 => μ ++ pow μ n

@[simp] theorem pow_zero (μ : List α) : pow μ 0 = [] := rfl

@[simp] theorem pow_succ (μ : List α) (n : ℕ) : pow μ (n + 1) = μ ++ pow μ n := rfl

@[simp] theorem length_pow (μ : List α) (n : ℕ) : (pow μ n).length = n * μ.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem pow_prefix_append (μ : List α) (n : ℕ) : pow μ n <+: μ ++ pow μ n := by
  induction n with
  | zero => exact List.nil_prefix
  | succ n ih => exact (List.prefix_append_right_inj μ).mpr ih

/-- Every power `pow u n` has period `u.length`. -/
theorem hasPeriod_pow (u : List α) (n : ℕ) : (pow u n).HasPeriod u.length := by
  cases n with
  | zero => simp
  | succ n =>
    change pow u (n + 1) <+: (pow u (n + 1)).take u.length ++ pow u (n + 1)
    rw [pow_succ, List.take_left]
    exact pow_prefix_append u (n + 1)

/-- Indexing into a power of a nonempty word reduces modulo the base word's length. -/
theorem getElem?_pow {u : List α} {n q : ℕ} (hu : u ≠ []) (hi : n < (pow u q).length) :
    (pow u q)[n]? = u[n % u.length]? := by
  rw [← (hasPeriod_pow u q).getElem?_mod u.length n (pow u q) hi]
  cases q with
  | zero => simp at hi
  | succ q =>
    exact List.getElem?_append_left (Nat.mod_lt _ (List.length_pos_iff.mpr hu))

end DeciENSSE.Tuple.Words
