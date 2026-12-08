import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

/-! # Ordered tree labels

Bottom (`⊥`), constructor (`f`), and top (`⊤`) form the three-element chain of tree node labels.

## Main declarations

- `Sym`: the labels `⊥`, `f`, and `⊤`, with `Fintype` and `LinearOrder` instances.
- `Sym.rank`: the rank embedding realizing `⊥ < f < ⊤`.
-/

namespace DeciENSSE

/-- The three tree node labels, ordered as bottom, constructor, and top. -/
inductive Sym where
  /-- The bottom label `⊥`. -/
  | bot
  /-- The constructor label `f`. -/
  | f
  /-- The top label `⊤`. -/
  | top
  deriving DecidableEq, Repr

namespace Sym

/-- The three labels form a finite type. -/
instance : Fintype Sym where
  elems := {.bot, .f, .top}
  complete := by
    intro s
    cases s <;> simp

/-- Numerical rank inducing the executable linear order `⊥ < f < ⊤`. -/
def rank : Sym → ℕ
  | bot => 0
  | f => 1
  | top => 2

/-- Distinct labels have distinct ranks. -/
theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

/-- Labels are linearly ordered by rank: `⊥ < f < ⊤`. -/
instance : LinearOrder Sym := LinearOrder.lift' rank rank_injective

/-- `⊥` is the least label. -/
@[simp] theorem bot_le (a : Sym) : bot ≤ a := by
  cases a <;> decide

/-- `⊤` is the greatest label. -/
@[simp] theorem le_top (a : Sym) : a ≤ top := by
  cases a <;> decide

/-- Only `⊥` lies below `⊥`. -/
@[simp] theorem le_bot_iff (a : Sym) : a ≤ bot ↔ a = bot := by
  cases a <;> decide

/-- Only `⊤` lies above `⊤`. -/
@[simp] theorem top_le_iff (a : Sym) : top ≤ a ↔ a = top := by
  cases a <;> decide

end Sym

end DeciENSSE
