import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Descriptive.Tree

/-! # Prefix-closed sets and covariant pushdown rules

Two foundational structures used throughout the core development:

* Prefix-closed sets of words over `Fin n` are modeled by Mathlib's `Descriptive.tree (Fin n)`.
  The non-bottom cones of `Core.Full.AC` are such sets, and `PrefixSet.node` constructs the set
  of a constructor node from those of its children.
* A covariant pushdown system is a list of rules `Lit`: variable inequalities `u ≤ v` and
  constructor bounds `f(a) ≤ u` and `u ≤ f(a)`. A configuration `(v, w)` pairs a variable with
  a stack word, and each rule acts as a pushdown move (`Move`): an inequality copies the stack,
  a lower bound pushes a child direction, and an upper bound pops it. `Core.Mixed.signedSys`
  produces these systems from the signed translation of a full system, and `Core.Automata`
  summarizes their move paths.

## Main declarations

- `PrefixSet.node`: constructor node on prefix-closed sets of words.
- `Lit`, `Lit.fLeArgs?`, `Lit.leFArgs?`: covariant pushdown rules and their computable accessors.
- `Config`, `Move`: pushdown configurations and single-step moves.
-/

namespace DeciENSSE.Core

variable {n : ℕ}

/-! ## Prefix-closed sets of words

Mathlib's `Descriptive.tree (Fin n)` is the complete lattice of prefix-closed sets of words,
ordered by inclusion: `⊥` is the empty set, `⊤` is the set of all words, and
`Descriptive.Tree.subAt t w` is the residual of `t` at `w`, consisting of all words `v` such that
`w ++ v ∈ t`. -/

namespace PrefixSet

/-- The prefix-closed set containing `[]` and `i :: w` for every `w ∈ a i`. -/
def node (a : Fin n → Descriptive.tree (Fin n)) : Descriptive.tree (Fin n) where
  val := {w | match w with
    | [] => True
    | i :: v => v ∈ a i}
  property := by
    rintro (_ | ⟨i, u⟩) b h
    · trivial
    · exact (a i).property h

/-- The empty word belongs to every constructor `node`. -/
@[simp] theorem nil_mem_node (a : Fin n → Descriptive.tree (Fin n)) : [] ∈ node a := trivial

/-- A nonempty word `i :: w` belongs to `node a` if and only if `w ∈ a i`. -/
@[simp] theorem cons_mem_node (a : Fin n → Descriptive.tree (Fin n)) (i : Fin n)
    (w : List (Fin n)) : i :: w ∈ node a ↔ w ∈ a i := Iff.rfl

end PrefixSet

/-! ## Covariant pushdown rules -/

/-- The rules of a covariant pushdown constraint system. -/
inductive Lit (n : ℕ) (V : Type*) where
  /-- Variable inequality `u ≤ v`. -/
  | le (u v : V)
  /-- Constructor lower bound `f(a) ≤ u`. -/
  | fLe (a : Fin n → V) (u : V)
  /-- Constructor upper bound `u ≤ f(a)`. -/
  | leF (u : V) (a : Fin n → V)
  deriving DecidableEq

/-- Extract the arguments of a constructor lower bound, for computable list searches. -/
def Lit.fLeArgs? {V : Type*} : Lit n V → Option ((Fin n → V) × V)
  | .fLe a u => some (a, u)
  | _ => none

/-- Extract the arguments of a constructor upper bound, for computable list searches. -/
def Lit.leFArgs? {V : Type*} : Lit n V → Option (V × (Fin n → V))
  | .leF u a => some (u, a)
  | _ => none

/-- `Lit.fLeArgs?` matches precisely constructor lower bounds. -/
@[simp] theorem Lit.mem_fLeArgs? {V : Type*} (l : Lit n V) (a : Fin n → V) (u : V) :
    (a, u) ∈ l.fLeArgs? ↔ l = .fLe a u := by
  cases l <;> simp [Lit.fLeArgs?]

/-- `Lit.leFArgs?` matches precisely constructor upper bounds. -/
@[simp] theorem Lit.mem_leFArgs? {V : Type*} (l : Lit n V) (u : V) (a : Fin n → V) :
    (u, a) ∈ l.leFArgs? ↔ l = .leF u a := by
  cases l <;> simp [Lit.leFArgs?]

/-- Searching constructor lower bounds via `fLeArgs?` quantifies over `Lit.fLe` entries of `χ`. -/
theorem exists_fLeArgs_iff {V : Type*} (χ : List (Lit n V))
    (F : ((Fin n → V) × V) → Prop) :
    (∃ l ∈ χ, ∃ p ∈ l.fLeArgs?, F p) ↔ ∃ a u, Lit.fLe a u ∈ χ ∧ F (a, u) := by
  constructor
  · rintro ⟨l, hl, ⟨a, u⟩, hp, h⟩
    have he := (Lit.mem_fLeArgs? l a u).mp hp
    subst l
    exact ⟨a, u, hl, h⟩
  · rintro ⟨a, u, hl, h⟩
    exact ⟨.fLe a u, hl, (a, u), (Lit.mem_fLeArgs? _ _ _).mpr rfl, h⟩

/-- Searching constructor upper bounds via `leFArgs?` quantifies over `Lit.leF` entries of `χ`. -/
theorem exists_leFArgs_iff {V : Type*} (χ : List (Lit n V))
    (F : (V × (Fin n → V)) → Prop) :
    (∃ l ∈ χ, ∃ p ∈ l.leFArgs?, F p) ↔ ∃ u a, Lit.leF u a ∈ χ ∧ F (u, a) := by
  constructor
  · rintro ⟨l, hl, ⟨u, a⟩, hp, h⟩
    have he := (Lit.mem_leFArgs? l u a).mp hp
    subst l
    exact ⟨u, a, hl, h⟩
  · rintro ⟨u, a, hl, h⟩
    exact ⟨.leF u a, hl, (u, a), (Lit.mem_leFArgs? _ _ _).mpr rfl, h⟩

/-- A pushdown configuration pairing a variable with a stack word. -/
abbrev Config (n : ℕ) (V : Type*) := V × List (Fin n)

/-- Single-step pushdown moves on configurations: an inequality copies the stack, a lower bound
`f(a) ≤ u` pushes `i` from `a i` to `u`, and an upper bound `u ≤ f(a)` pops `i` from `u` to
`a i`. -/
inductive Move {V : Type*} (χ : List (Lit n V)) : Config n V → Config n V → Prop
  /-- Copy the stack along a variable inequality `u ≤ v`. -/
  | copy {u v w} : Lit.le u v ∈ χ → Move χ (u, w) (v, w)
  /-- Push direction `i` along a constructor lower bound `f(a) ≤ u`. -/
  | push {a u w} (i : Fin n) : Lit.fLe a u ∈ χ → Move χ (a i, w) (u, i :: w)
  /-- Pop direction `i` along a constructor upper bound `u ≤ f(a)`. -/
  | pop {u a w} (i : Fin n) : Lit.leF u a ∈ χ → Move χ (u, i :: w) (a i, w)

end DeciENSSE.Core
