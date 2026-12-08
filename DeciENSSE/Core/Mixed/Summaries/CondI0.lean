import DeciENSSE.Core.Mixed.Summaries.Sat

/-! # Computable condition (I0)

A failure of condition (I0) is a visible leaf atom belonging to `leastClosure c ψ` but not to
`leastClosure c φ`. The parallel product of the two `muDFA` automata detects such failures, and
loop deletion bounds a shortest witness strictly below `condI0Bound X Z` (`exists_short_failureI0`).
Searching all paths up to that bound decides `CondI0` at every arity (`decideCondI0`).

## Main declarations

- `FailureI0`, `failureI0_iff`, `not_condI0_iff`: witness predicate for failures of (I0).
- `condI0Bound`, `exists_short_failureI0`, `condI0_bounded`: loop-erasure length bound.
- `decideCondI0`, `decideCondI0_correct`: computable decision procedure for (I0).
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- A witness to the failure of (I0) at signed visible variable `p` and path `w`: accepted by
`muDFA c ψ` but rejected by `muDFA c φ`. -/
def FailureI0 (p : X × Bool) (w : List (Fin n)) : Prop :=
  ((muDFA c ψ (.inl p.1, p.2)).run w).2 = true ∧ ¬ ((muDFA c φ p).run w).2 = true

/-- `FailureI0` is decidable on fixed inputs. -/
instance (p : X × Bool) (w : List (Fin n)) : Decidable (FailureI0 c φ ψ p w) :=
  inferInstanceAs
    (Decidable (((muDFA c ψ (.inl p.1, p.2)).run w).2 = true ∧ ¬ ((muDFA c φ p).run w).2 = true))

/-- `FailureI0` characterizes visible atoms in `leastClosure c ψ \ leastClosure c φ`. -/
theorem failureI0_iff (p : X × Bool) (w : List (Fin n)) :
    FailureI0 c φ ψ p w ↔
      (.inl p.1, p.2, w) ∈ leastClosure c ψ ∧ (p.1, p.2, w) ∉ leastClosure c φ := by
  simp only [FailureI0, muDFA_accept]

/-- Product-state count bounding the length of a shortest witness to a failure of (I0). -/
def condI0Bound (X Z : Type*) [Fintype X] [Fintype Z] : ℕ :=
  Fintype.card (MuState (X ⊕ Z) × MuState X)

/-- Every failure of (I0) admits a witness strictly shorter than `condI0Bound X Z` by loop deletion
on the product automaton. -/
theorem exists_short_failureI0 {p : X × Bool} {w : List (Fin n)} (h : FailureI0 c φ ψ p w) :
    ∃ u, u.length < condI0Bound X Z ∧ FailureI0 c φ ψ p u := by
  let M := (muDFA c ψ (.inl p.1, p.2)).prod (muDFA c φ p)
  obtain ⟨u, hu, _, he⟩ := M.exists_short_safe_path (fun _ => True) M.start w
    ((M.pathSafe_iff _ _ _).mpr (by simp))
  change M.run u = M.run w at he
  have hh : (M.run w).1.2 = true ∧ ¬ (M.run w).2.2 = true := by
    simpa only [M, LDFA.prod_run, FailureI0] using h
  refine ⟨u, hu, ?_⟩
  rw [← he] at hh
  simpa only [M, LDFA.prod_run, FailureI0] using hh

/-- Condition (I0) fails if and only if some `FailureI0` witness exists. -/
theorem not_condI0_iff : ¬ CondI0 c φ ψ ↔ ∃ p w, FailureI0 c φ ψ p w := by
  classical
  simp only [CondI0, Set.subset_def, not_forall]
  constructor
  · rintro ⟨⟨x, s, w⟩, hψ, hφ⟩
    exact ⟨(x, s), w, (failureI0_iff c φ ψ (x, s) w).mpr ⟨hψ, hφ⟩⟩
  · rintro ⟨⟨x, s⟩, w, hh⟩
    obtain ⟨hψ, hφ⟩ := (failureI0_iff c φ ψ (x, s) w).mp hh
    exact ⟨(x, s, w), hψ, hφ⟩

/-- Condition (I0) holds if and only if no failure occurs within `condI0Bound X Z`. -/
theorem condI0_bounded : CondI0 c φ ψ ↔
    ¬ ∃ p, ∃ w ∈ wordsUpTo (condI0Bound X Z), FailureI0 c φ ψ p w := by
  classical
  rw [← not_iff_not, not_condI0_iff, not_not]
  constructor
  · rintro ⟨p, w, hh⟩
    obtain ⟨u, hu, hh⟩ := exists_short_failureI0 c φ ψ hh
    exact ⟨p, u, (mem_wordsUpTo _ _).mpr (Nat.le_of_lt hu), hh⟩
  · rintro ⟨p, w, _, hh⟩
    exact ⟨p, w, hh⟩

/-- Executable decision procedure for condition (I0), with no satisfiability assumption. -/
def decideCondI0 : Decidable (CondI0 c φ ψ) :=
  decidable_of_iff
    (¬ ∃ p, ∃ w ∈ wordsUpTo (condI0Bound X Z), FailureI0 c φ ψ p w)
    (condI0_bounded c φ ψ).symm

/-- `decideCondI0` returns `true` if and only if condition (I0) holds. -/
theorem decideCondI0_correct :
    @decide (CondI0 c φ ψ) (decideCondI0 c φ ψ) = true ↔ CondI0 c φ ψ :=
  @decide_eq_true_iff _ (decideCondI0 c φ ψ)

end DeciENSSE.Core.Mixed
