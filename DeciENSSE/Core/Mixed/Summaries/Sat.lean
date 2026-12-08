import Mathlib.Basic.Finite.Prod
import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Mixed.Summaries.Membership
import DeciENSSE.Core.Mixed.Classes.SignSelection

/-! # Computable satisfiability and regular models with variance

A constraint system under variance `c` is satisfiable if and only if its signed translation has no
label clash (`SignSelection.sat_iff_not_labelClash`), which `decideSat` tests executably at every
arity. For a satisfiable system, the least model `leastClosure` has leaf cones recognized by the
finite automaton `muDFA` (`muDFA_accept`), which tracks lower summaries and latches on the first
prefix meeting `factReachableVariables`. Consequently, each tree in the least model has finitely
many subtrees, proving that every satisfiable system admits a regular solution
(`satisfiable_regular`). The `mu` prefix (`muDFA`, `MuState`, `MuCollision`) refers to `μ`, the
standard notation for the least model `leastClosure`.

## Main declarations

- `MuState`, `muDFA`, `muDFA_run`, `muDFA_accept`: finite automaton recognizing `leastClosure`.
- `MuCollision`, `muCollision_iff`: simultaneous acceptance of both signs of a variable at a path.
- `decideSat`, `decideSat_correct`: computable satisfiability decision procedure.
- `leaf_subtree`, `residuals_finite`, `satisfiable_regular`: regular models for satisfiable systems.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ}

section LeastModelAutomaton

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (c : Fin n → Bool) (χ : List (LitT n V))

/-- State of `muDFA`: current lower summary paired with a latched hit bit. -/
abbrev MuState (V : Type*) := Finset (V × Bool) × Bool

/-- Finite automaton recognizing the leaf atoms of `leastClosure c χ` for signed variable `p`. Its
state tracks the lower summary along the path and sets the Boolean flag permanently once some
prefix summary meets `factReachableVariables c χ`. -/
def muDFA (p : V × Bool) : LDFA (Fin n) (MuState V) where
  start := (Automata.down (signedSys c χ) p,
    decide ((Automata.down (signedSys c χ) p ∩ factReachableVariables c χ).Nonempty))
  step S b :=
    let Q := Automata.qstep (signedSys c χ) S.1 b
    (Q, S.2 || decide ((Q ∩ factReachableVariables c χ).Nonempty))

/-- Running `muDFA` tracks the lower summary and latches when any prefix meets
`factReachableVariables`. -/
theorem muDFA_run (p : V × Bool) (w : List (Fin n)) :
    ((muDFA c χ p).run w).1 = Automata.Q (signedSys c χ) p w ∧
    (((muDFA c χ p).run w).2 = true ↔ ∃ e ≤ w.length,
      (Automata.Q (signedSys c χ) p (w.take e) ∩ factReachableVariables c χ).Nonempty) := by
  induction w using List.reverseRecOn with
  | nil => simp [muDFA, LDFA.run_eq_runFrom, LDFA.runFrom]
  | append_singleton w b ih =>
    rw [LDFA.run_snoc]
    change Automata.qstep (signedSys c χ) _ b = _ ∧
      ((_ || decide ((Automata.qstep (signedSys c χ) _ b ∩
        factReachableVariables c χ).Nonempty)) = true ↔ _)
    rw [ih.1, ← Automata.Q_snoc]
    refine ⟨rfl, ?_⟩
    rw [Bool.or_eq_true, decide_eq_true_eq, ih.2]
    exact (exists_prefix_snoc
      (fun t => (Automata.Q (signedSys c χ) p t ∩ factReachableVariables c χ).Nonempty) w b).symm

/-- `muDFA` accepts precisely the paths of `p` belonging to `leastClosure c χ`. -/
theorem muDFA_accept (p : V × Bool) (w : List (Fin n)) :
    ((muDFA c χ p).run w).2 = true ↔ (p.1, p.2, w) ∈ leastClosure c χ :=
  (muDFA_run c χ p w).2.trans leastClosure_membership.symm

/-- Both signed copies of `v` are accepted by `muDFA` at `w`. -/
def MuCollision (v : V) (w : List (Fin n)) : Prop :=
  ((muDFA c χ (v, false)).run w).2 = true ∧ ((muDFA c χ (v, true)).run w).2 = true

/-- `MuCollision` holds if and only if both opposite leaf atoms of `v` at `w` lie in
`leastClosure c χ`. -/
theorem muCollision_iff (v : V) (w : List (Fin n)) :
    MuCollision c χ v w ↔ (v, false, w) ∈ leastClosure c χ ∧ (v, true, w) ∈ leastClosure c χ := by
  simp only [MuCollision, muDFA_accept]

/-- Executable satisfiability test under arbitrary variance, via `SignSelection.satB`. -/
def decideSat : Decidable (∃ ρ, SatT c ρ χ) :=
  decidable_of_iff (SignSelection.satB c χ = true) (SignSelection.satB_iff c χ)

/-- `decideSat` returns `true` if and only if `χ` is satisfiable. -/
theorem decideSat_correct :
    @decide (∃ ρ, SatT c ρ χ) (decideSat c χ) = true ↔ ∃ ρ, SatT c ρ χ :=
  @decide_eq_true_iff _ (decideSat c χ)

end LeastModelAutomaton

/-! ## Regular models -/

/-- Leaf cones of a subtree `t.subtree w = some u` are the `w`-residuals of the leaf cones of `t`,
with sign shifted by `polarity c w`. -/
theorem leaf_subtree (c : Fin n → Bool) {t u : Tree n} {w : List (Fin n)}
    (h : t.subtree w = some u) (s : Bool) (x : List (Fin n)) :
    x ∈ leaf c u s ↔ w ++ x ∈ leaf c t (Bool.xor s (polarity c w)) := by
  induction w generalizing t with
  | nil =>
    rw [Tree.subtree_nil, Option.some.injEq] at h
    subst h
    simp
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp [Tree.subtree] at h
    · simp [Tree.subtree] at h
    · rw [List.cons_append, leaf_node_cons, ih (t := a i) h, polarity_cons]
      cases s <;> cases c i <;> cases polarity c w <;> rfl

/-- Any language recognized by a finite-state `LDFA` has finitely many left residuals. -/
theorem residuals_finite {S : Type*} [Finite S] (M : LDFA (Fin n) S) (P : S → Prop) :
    (Set.range fun w : List (Fin n) => {x | P (M.run (w ++ x))}).Finite := by
  apply (Set.finite_range fun q : S => {x : List (Fin n) | P (M.runFrom q x)}).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨M.run w, by simp [LDFA.run_eq_runFrom]⟩

/-- Every satisfiable system over finitely many variables admits a regular solution: the trees of
the least model have leaf cones recognized by `muDFA`, hence finitely many subtrees. -/
theorem satisfiable_regular {V : Type*} [Fintype V] (c : Fin n → Bool) {χ : List (LitT n V)}
    (h : ∃ ρ, SatT c ρ χ) : SatisfiableIn IsRegular c χ := by
  classical
  obtain ⟨hn, hd⟩ := sat_iff_leastClosure.mp h
  obtain ⟨ρ, hρ, hS⟩ := isSolution_iff_assignment.mp
    (⟨hull_closed _, fun {_} => hull_facts _, hn, hd⟩ : IsSolution c χ (leastClosure c χ))
  refine ⟨ρ, fun v => (Characterization.unfold_range_iff _).mpr ?_, hρ⟩
  have hleaf (s : Bool) (w : List (Fin n)) :
      w ∈ leaf c (ρ v) s ↔ ((muDFA c χ (v, s)).run w).2 = true := by
    rw [muDFA_accept]
    exact Set.ext_iff.mp hS (v, s, w)
  let R := fun s : Bool =>
    Set.range fun w : List (Fin n) => {x | ((muDFA c χ (v, s)).run (w ++ x)).2 = true}
  have hR : (R false ∪ R true).Finite :=
    (residuals_finite (muDFA c χ (v, false)) (fun q => q.2 = true)).union
      (residuals_finite (muDFA c χ (v, true)) (fun q => q.2 = true))
  apply Set.Finite.of_finite_image
    (f := fun u : Tree n => (leaf c u false, leaf c u true))
  · apply (hR.prod hR).subset
    rintro _ ⟨u, ⟨w, hw⟩, rfl⟩
    have hs (s : Bool) : leaf c u s ∈ R false ∪ R true := by
      have he : leaf c u s = {x | ((muDFA c χ (v, Bool.xor s (polarity c w))).run
          (w ++ x)).2 = true} := by
        ext x
        rw [leaf_subtree c hw s x, hleaf]
        rfl
      rw [he]
      cases Bool.xor s (polarity c w)
      · exact Or.inl ⟨w, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
    exact ⟨hs false, hs true⟩
  · intro u _ u' _ he
    exact leaf_injective c fun s => by
      cases s
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he

end DeciENSSE.Core.Mixed
