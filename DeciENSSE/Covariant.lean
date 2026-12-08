import DeciENSSE.Counterexamples
import DeciENSSE.Main

/-! # Short certificates for covariant existential entailment

For a covariant constructor of any arity (in particular, a binary covariant constructor), every
failed entailment between satisfiable systems over arbitrary, regular, or finite trees admits a
counterexample word of length at most `2 ^ E(v, h) + 1` (including the separator), where `v` and
`h` count visible and hidden variables and `E = Core.Mixed.extractedHoleExponent`.

Because covariant moves preserve signs (`moves_sign_covariant`), self-events cannot occur
(`selfEvent_covariant`), reducing liveness to absence of `UnitDead` and bounding failures of (U)
directly by the state count of `targetDFA` (`exists_short_unitHole_covariant`).

## Main declarations

- `exists_short_counterexampleWord_binary_covariant`, `exists_short_counterexampleWord_covariant`:
  binary covariant certificate theorem and its generalization to all arities.
- `reach_sign_covariant`, `selfEvent_covariant`, `live_iff_not_unitDead_covariant`: sign
  preservation eliminates self-events and reduces liveness to unit-deadness.
- `exists_short_unitHole_covariant`, `not_condU_iff_short_covariant`: failures of (U) are
  witnessed within `Fintype.card (TargetState X Z)` steps.
- `exists_short_counterexampleWord_gadget_covariant`: certificate bound for `{⊥, f}`.
- `decideExistsEntailsCovariant`, `decideExistsEntailsCovariant_correct`: covariant specialization
  of the public decider.
-/

namespace DeciENSSE

open Core.Full Core.Mixed Core.Words

variable {n : ℕ} {X Z : Type*} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

local notation "cov" => fun _ => false

/-- Pure moves of a covariant system preserve signs along every path. -/
theorem moves_sign_covariant {a b : Config n X} (path : Moves cov φ a b) :
    b.2.1 = a.2.1 := by
  simpa using moves_sign path

/-- Clause reachability in a covariant system preserves signs, including under extensions. -/
theorem reach_sign_covariant {a b : Config n X} (path : Reach cov φ a b) :
    b.2.1 = a.2.1 := by
  obtain ⟨_, moves⟩ := reach_iff_moves.mp path
  simpa using moves_sign_covariant moves

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- The two signed variables of an extracted covariant head event share the same sign. -/
theorem extractedInstance_head_sign_covariant {p q : X × Bool} {u t : List (Fin n)}
    (head : (extractedInstance cov φ ψ p q).HasHeadEvent u t) : q.2 = p.2 :=
  moves_sign_covariant ((extractedInstance_head p q u t).mp head)

/-- No self-event can occur in a covariant system because a self-event returns to the opposite
sign. -/
theorem selfEvent_covariant (p : X × Bool) (w : List (Fin n)) (i j : ℕ) :
    ¬ SelfEvent cov φ p w i j := by
  intro event
  obtain ⟨_, path⟩ := selfEvent_return event
  have eq : (!p.2) = p.2 := reach_sign_covariant path
  cases p.2 <;> simp_all

/-- In a satisfiable covariant system, dead seeds are precisely the unit-dead seeds. -/
theorem not_live_iff_unitDead_covariant (hφ : ∃ ρ, SatT cov ρ φ) (p : X × Bool)
    (w : List (Fin n)) : ¬ Live cov φ (p.1, p.2, w) ↔ UnitDead cov φ p w := by
  rw [dead_iff_unit_or_self (sat_iff_leastClosure.mp hφ)]
  simp [selfEvent_covariant]

/-- In a satisfiable covariant system, live seeds are precisely those outside `UnitDead`. -/
theorem live_iff_not_unitDead_covariant (hφ : ∃ ρ, SatT cov ρ φ) (p : X × Bool)
    (w : List (Fin n)) : Live cov φ (p.1, p.2, w) ↔ ¬ UnitDead cov φ p w := by
  simpa using not_congr (not_live_iff_unitDead_covariant hφ p w)

/-- A covariant unit hole is recognized directly by the endpoint of `targetDFA`. -/
theorem unitHole_iff_targetUnit_covariant (p : X × Bool) (w : List (Fin n)) :
    UnitHole cov φ ψ p w ↔ (targetDFA cov φ ψ p).run w ∈ targetUnit cov φ ψ := by
  rw [targetDFA_unit, UnitHole, and_iff_left (selfEvent_covariant p w)]

/-- Every reachable covariant unit hole has a witness shorter than `|TargetState X Z|`. -/
theorem exists_short_unitHole_covariant (p : X × Bool) (hole : ∃ w, UnitHole cov φ ψ p w) :
    ∃ w, w.length < Fintype.card (TargetState X Z) ∧ UnitHole cov φ ψ p w := by
  obtain ⟨w, hw⟩ := hole
  let M := targetDFA cov φ ψ p
  obtain ⟨u, short, _, endpoint⟩ := M.exists_short_safe_path (fun _ => True) M.start w
    ((M.pathSafe_iff _ _ _).mpr (by simp))
  change M.run u = M.run w at endpoint
  exact ⟨u, short, (unitHole_iff_targetUnit_covariant p u).mpr
    (endpoint ▸ (unitHole_iff_targetUnit_covariant p w).mp hw)⟩

/-- For satisfiable `φ`, covariant condition (U) fails if and only if a short run reaches
`targetUnit`. -/
theorem not_condU_iff_short_covariant (hφ : ∃ ρ, SatT cov ρ φ) :
    ¬ CondU cov φ ψ ↔ ∃ p w, w.length < Fintype.card (TargetState X Z) ∧
      (targetDFA cov φ ψ p).run w ∈ targetUnit cov φ ψ := by
  rw [condU_iff_no_unitHole hφ]
  push Not
  constructor
  · rintro ⟨p, hole⟩
    obtain ⟨w, short, hw⟩ := exists_short_unitHole_covariant p hole
    exact ⟨p, w, short, (unitHole_iff_targetUnit_covariant p w).mp hw⟩
  · rintro ⟨p, w, _, hw⟩
    exact ⟨p, w, (unitHole_iff_targetUnit_covariant p w).mpr hw⟩

/-- In every arity and tree class, a failed covariant entailment between satisfiable systems has a
counterexample word of length at most `2 ^ extractedHoleExponent |X| |Z| + 1`. -/
theorem exists_short_counterexampleWord_covariant (D : TreeClass)
    (hφ : SatisfiableIn D.Contains cov φ) (hψ : SatisfiableIn D.Contains cov ψ)
    (failure : ¬ ExistsEntailsTIn D.Contains cov φ ψ) :
    ∃ k, ∃ w : CounterexampleWord cov φ ψ k,
      w.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) + 1 := by
  have sat := TreeClass.satisfiable hφ
  have exponent (v h : ℕ) : 2 * v + 2 * (v + h) + 2 ≤ extractedHoleExponent v h := by
    unfold extractedHoleExponent
    ring_nf
    omega
  by_cases hi : CondI0 cov φ ψ
  · by_cases hu : CondU cov φ ψ
    · have allTrees := mt (D.existsEntailsTIn_iff hφ hψ).mpr failure
      have hii : ¬ CondII cov φ ψ := fun hc =>
        allTrees ((existsEntailsT_iff_conditions sat (TreeClass.satisfiable hψ)).mpr
          ⟨hi, hu, hc⟩)
      obtain ⟨w, short⟩ := CounterexampleWord.exists_short_hole sat hu hii
      exact ⟨_, w, short⟩
    · obtain ⟨p, w, short, endpoint⟩ := (not_condU_iff_short_covariant sat).mp hu
      obtain ⟨dead, live⟩ := (unitHole_iff_dead_live sat p w).mp
        ((unitHole_iff_targetUnit_covariant p w).mpr endpoint)
      rw [card_targetState] at short
      have exp := exponent (Fintype.card X) (Fintype.card Z)
      exact ⟨_, .ofU p w live dead, Nat.le_succ_of_le
        (short.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  · obtain ⟨w, short⟩ := CounterexampleWord.exists_short_conditionI0 hi
    exact ⟨_, w, Nat.le_succ_of_le (short.le.trans
      (Nat.pow_le_pow_right (by decide) (exponent _ _)))⟩

/-- For a binary covariant constructor over arbitrary, regular, or finite trees, a failed entailment
between satisfiable systems has a counterexample word of length at most
`2 ^ extractedHoleExponent |X| |Z| + 1`. -/
theorem exists_short_counterexampleWord_binary_covariant (D : TreeClass)
    {φ : List (LitT 2 X)} {ψ : List (LitT 2 (X ⊕ Z))}
    (hφ : SatisfiableIn D.Contains cov φ) (hψ : SatisfiableIn D.Contains cov ψ)
    (failure : ¬ ExistsEntailsTIn D.Contains cov φ ψ) :
    ∃ k, ∃ w : CounterexampleWord cov φ ψ k,
      w.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) + 1 :=
  exists_short_counterexampleWord_covariant D hφ hψ failure

/-- Over the top-free signature `{⊥, f}`, the guard gadget adds one visible and one hidden variable,
yielding the bound `2 ^ extractedHoleExponent (|X| + 1) (|Z| + 1) + 1` in every tree class. -/
theorem exists_short_counterexampleWord_gadget_covariant (D : TreeClass)
    {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z} (hzs : ∀ z, z ∈ zs)
    (hφ : SatisfiableIn (fun t => TopFree t ∧ D.Contains t) cov φ)
    (hψ : SatisfiableIn (fun t => TopFree t ∧ D.Contains t) cov ψ)
    (failure : ¬ ExistsEntailsTIn (fun t => TopFree t ∧ D.Contains t) cov φ ψ) :
    ∃ k, ∃ w : CounterexampleWord cov (TopFree.gadgetAnte xs φ) (TopFree.gadgetCons zs ψ) k,
      w.length ≤ 2 ^ extractedHoleExponent (Fintype.card X + 1) (Fintype.card Z + 1) + 1 := by
  simpa only [Fintype.card_option] using exists_short_counterexampleWord_covariant D
    (TopFree.satisfiableIn_gadgetAnte D.hasGuards hxs φ hφ)
    (TopFree.satisfiableIn_gadgetCons D.hasGuards hzs ψ hψ)
    (mt (TopFree.existsEntailsTIn_iff_gadget D.hasGuards hxs hzs φ ψ).mpr failure)

/-- Decide arbitrary-tree existential entailment for a covariant constructor of any arity. -/
abbrev decideExistsEntailsCovariant {k h : ℕ} (φ : EConstraint n k)
    (ψ : EConstraint n (k + h)) : Decidable (ExistsEntails cov φ ψ) :=
  decideExistsEntails cov φ ψ

/-- `decideExistsEntailsCovariant` returns `true` if and only if covariant entailment holds. -/
theorem decideExistsEntailsCovariant_correct {k h : ℕ} (φ : EConstraint n k)
    (ψ : EConstraint n (k + h)) :
    @decide _ (decideExistsEntailsCovariant φ ψ) = true ↔ ExistsEntails cov φ ψ :=
  decideExistsEntails_correct cov φ ψ

end DeciENSSE
