import DeciENSSE.Core.Mixed.Extract.Extract
import DeciENSSE.Core.Mixed.Unit.UnitAction

/-! # The table of an extracted instance and its word actions

The marked descent operates on a single two-coordinate `Tuple.Readers.Table`. For an extracted
instance, `joint` runs on each word the spine automaton `A`, the spine head automaton `A'`, and the
target automaton `B` (whose last component already holds the target head automaton `B'`). Equal
table states at two cuts therefore imply equal states across all four automata (`equal_cuts`).

`State X Z` has `2 ^ (4v + 4(v + h) + 1)` elements (`card_state`), and its word actions are encoded
by singleton images of the two lower automata together with `TargetCode`, giving at most
`2 ^ (2(2v)² + 2(2(v + h))² + 2v)` word actions (`extracted_actionBound`).

## Main declarations

- `State`, `joint`, `table`: combined state space and two-coordinate table of an extracted instance.
- `stateBits`, `card_state`: state-space bit count and cardinality.
- `actionBits`, `extracted_actionBound`: word-action bit count and action bound.
- `equal_cuts`: equal table states identify all four automaton states.
-/

namespace DeciENSSE.Core.Mixed.HoleBound

open Core Core.Full Core.Words Core.Mixed Tuple Tuple.Readers Tuple.Holes.Trie Finset
open Core.Automata (qstep_atomic)

/-- Combined table state: lower antecedent summary, lower consequent summary, and target state. -/
abbrev State (X Z : Type*) :=
  (Finset (X × Bool) × Finset ((X ⊕ Z) × Bool)) × TargetState X Z

/-- Action codes for `State`: singleton images for both lower automata paired with a
`TargetCode`. -/
abbrev Codes (V W : Type*) :=
  ((V → Finset V) × (W → Finset W)) × TargetCode V W

/-- State-space bit count `4v + 4(v + h) + 1` for `v` visible and `h` hidden variables. -/
def stateBits (v h : ℕ) : ℕ := 4 * v + 4 * (v + h) + 1

/-- Action-code bit count `2(2v)² + 2(2(v + h))² + 2v` for `v` visible and `h` hidden variables. -/
def actionBits (v h : ℕ) : ℕ :=
  let m := 2 * v
  let l := 2 * (v + h)
  2 * m ^ 2 + 2 * l ^ 2 + m

/-- Cardinality of `State X Z`. -/
theorem card_state {X Z : Type*} [Fintype X] [Fintype Z] :
    Fintype.card (State X Z) = 2 ^ stateBits (Fintype.card X) (Fintype.card Z) := by
  simp only [State, TargetState, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_finset]
  rw [show (2 : ℕ) ^ (Fintype.card X * 2) * (2 * 2 ^ ((Fintype.card X + Fintype.card Z) * 2)) =
    2 ^ (Fintype.card X * 2 + (1 + (Fintype.card X + Fintype.card Z) * 2)) by
      rw [pow_add, pow_add, pow_one]]
  rw [← pow_add, ← pow_add]
  congr 1
  unfold stateBits
  ring

/-- Cardinality of `Codes (X × Bool) ((X ⊕ Z) × Bool)`. -/
theorem card_codes {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :
    Fintype.card (Codes (X × Bool) ((X ⊕ Z) × Bool)) =
      2 ^ actionBits (Fintype.card X) (Fintype.card Z) := by
  simp only [Codes, TargetCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_sum, Fintype.card_bool, ← pow_succ, ← pow_mul, ← pow_add]
  congr 1
  unfold actionBits
  ring

section Table

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))
variable (p q : X × Bool)

/-- Product of `A`, `A'`, and `B` of `extractedInstance` (the third component of `B` already tracks
`B'`). -/
def joint : LDFA (Fin n) (State X Z) :=
  let I := extractedInstance c φ ψ p q
  (I.A.prod I.A').prod I.B

/-- Word actions of `joint` are encoded by `Codes`. -/
theorem joint_codes : ActionCodes (joint c φ ψ p q).step (Codes (X × Bool) ((X ⊕ Z) × Bool)) :=
  ((atomic_codes (qstep_atomic (signedSys c φ))).prod
    (atomic_codes (qstep_atomic (signedSys c ψ)))).prod (target_codes c φ ψ p)

/-- Two-coordinate `Tuple.Readers.Table` for `joint`, with states numbered in `Type`. -/
noncomputable def table : Table (Fin n) (Fin (Fintype.card (State X Z))) 2 :=
  let M := (joint c φ ψ p q).rename (Fintype.equivFin (State X Z))
  ⟨M.step, fun _ => M.start⟩

/-- `table` admits at most `|Codes|` distinct word actions. -/
theorem table_actions :
    ActionBound (table c φ ψ p q).step (Fintype.card (Codes (X × Bool) ((X ⊕ Z) × Bool))) :=
  ((joint_codes c φ ψ p q).transport (Fintype.equivFin (State X Z))
    (fun _ _ => by simp [table, LDFA.rename])).actionBound

/-- `table` admits at most `2 ^ actionBits |X| |Z|` distinct word actions. -/
theorem extracted_actionBound : ActionBound (table c φ ψ p q).step
    (2 ^ actionBits (Fintype.card X) (Fintype.card Z)) := by
  rw [← card_codes (X := X) (Z := Z)]
  exact table_actions c φ ψ p q

/-- Equal table states at two cuts imply equal states in all four automata of
`extractedInstance`. -/
theorem equal_cuts {U W : Fin 2 → List (Fin n)} {i j : Fin 2} {s e : ℕ}
    (h : (table c φ ψ p q).runPrefix U i s = (table c φ ψ p q).runPrefix W j e) :
    let I := extractedInstance c φ ψ p q
    I.A.atCut (U i) s = I.A.atCut (W j) e ∧ I.A'.atCut (U i) s = I.A'.atCut (W j) e ∧
    I.B.atCut (U i) s = I.B.atCut (W j) e ∧ I.B'.atCut (U i) s = I.B'.atCut (W j) e := by
  let M := joint c φ ψ p q
  let f := Fintype.equivFin (State X Z)
  have value V k z : (table c φ ψ p q).runPrefix V k z = f (M.run ((V k).take z)) :=
    LDFA.rename_run M f _
  have he := f.injective ((value U i s).symm.trans (h.trans (value W j e)))
  simp only [M, joint, LDFA.prod_run, Prod.mk.injEq] at he
  refine ⟨he.1.1, he.1.2, he.2, ?_⟩
  have eq₁ := (targetDFA_run (c := c) (φ := φ) (ψ := ψ) p ((U i).take s)).2.2
  have eq₂ := (targetDFA_run (c := c) (φ := φ) (ψ := ψ) p ((W j).take e)).2.2
  exact eq₁.symm.trans ((congrArg (fun r : TargetState X Z => r.2.2) he.2).trans eq₂)

end Table

end DeciENSSE.Core.Mixed.HoleBound
