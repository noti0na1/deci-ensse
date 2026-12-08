import Mathlib.Tactic.Ring
import DeciENSSE.Core.Mixed.Unit.UnitReader
import DeciENSSE.Tuple.Holes.Trie.Paths

/-! # Word actions of the target automaton

A word `w` acts on a transition system `δ` by sending `q` to `runFrom δ q w`. When a finite type
`C` encodes every such transformation (`ActionCodes`), the number of distinct word actions is at
most `|C|` (`ActionCodes.actionBound`). For an atomic powerset automaton (`Core.Automata.Atomic`),
the singleton images suffice (`atomic_codes`), and adding a latched flag whose trigger distributes
over singletons adds one bit per element (`flag_codes`).

Applying this to `targetDFA c φ ψ p` encodes its word actions by one row per signed variable of
`φ` and `ψ` (`target_codes`). Adding the dead sink of `unitStructuralReader` yields at most
`unitActionCount v h = 2 ^ ((2v)² + 2v + (2(v+h))²) + 1` word actions (`unit_actionBound`), with
the `+ 1` accounting for the identity action of the empty word.

## Main declarations

- `ActionCodes`, `ActionCodes.prod`, `ActionCodes.transport`, `ActionCodes.actionBound`:
  encoding word actions.
- `atomic_codes`, `flagStep`, `flag_codes`: codes for powerset automata and latched flags.
- `TargetCode`, `target_codes`: codes for `targetDFA`.
- `unitStructuralReader_runFrom_some`, `unitStructuralReader_runFrom_none`: runs from arbitrary
  states.
- `unit_codes`, `unitActionCount`, `unit_actionBound`: word-action bound of `unitStructuralReader`.
-/

namespace DeciENSSE.Core.Mixed

open Core Core.Words Core.Full Tuple Finset
open Core.Automata (Atomic pstep_atomic)
open Tuple.Holes.Trie (ActionBound)

/-! ## Codes for word actions -/

variable {α V S R C E : Type*}

/-- Every word induces a state transformation represented by some code in `C`. -/
def ActionCodes (δ : S → α → S) (C : Type*) : Prop :=
  ∃ decode : C → S → S, ∀ w, ∃ c, ∀ s, decode c s = runFrom δ s w

/-- A finite code type bounds the number of distinct word actions by `|C|`. -/
theorem ActionCodes.actionBound {α S : Type} [Fintype C] {δ : S → α → S}
    (h : ActionCodes δ C) : ActionBound δ (Fintype.card C) := by
  classical
  obtain ⟨decode, hdecode⟩ := h
  refine ⟨univ.image decode, card_image_le.trans_eq card_univ, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hdecode w
  exact funext hc ▸ mem_image_of_mem decode (mem_univ c)

/-- For an atomic powerset transition, singleton images encode every word action. -/
theorem atomic_codes [DecidableEq V] {δ : Finset V → α → Finset V} (h : Atomic δ) :
    ActionCodes δ (V → Finset V) := by
  refine ⟨fun f S => S.biUnion f, fun w => ⟨fun v => runFrom δ {v} w, fun S => ?_⟩⟩
  ext v
  exact Finset.mem_biUnion.trans (h.run S w v).symm

private theorem run_product (δ : S → α → S) (ε : R → α → R) (s : S × R) (w : List α) :
    runFrom (fun p a => (δ p.1 a, ε p.2 a)) s w = (runFrom δ s.1 w, runFrom ε s.2 w) := by
  induction w generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Word actions on a product transition system are encoded by pairs of codes. -/
theorem ActionCodes.prod {δ : S → α → S} {ε : R → α → R}
    (hδ : ActionCodes δ C) (hε : ActionCodes ε E) :
    ActionCodes (fun (p : S × R) a => (δ p.1 a, ε p.2 a)) (C × E) := by
  obtain ⟨f, hf⟩ := hδ
  obtain ⟨g, hg⟩ := hε
  refine ⟨fun c s => (f c.1 s.1, g c.2 s.2), fun w => ?_⟩
  obtain ⟨a, ha⟩ := hf w
  obtain ⟨b, hb⟩ := hg w
  exact ⟨(a, b), fun s => by simp only [run_product, ha, hb]⟩

/-- Transporting a transition system along a state equivalence preserves action codes. -/
theorem ActionCodes.transport {δ : S → α → S} {ε : R → α → R} (h : ActionCodes δ C)
    (e : S ≃ R) (step : ∀ s a, e (δ s a) = ε (e s) a) : ActionCodes ε C := by
  have run (s : S) (w : List α) : e (runFrom δ s w) = runFrom ε (e s) w := by
    induction w generalizing s with
    | nil => rfl
    | cons _ _ ih => simp only [runFrom_cons, ih, step]
  obtain ⟨f, hf⟩ := h
  refine ⟨fun c r => e (f c (e.symm r)), fun w => ?_⟩
  obtain ⟨c, hc⟩ := hf w
  exact ⟨c, fun r => by simp only [hc, run, e.apply_symm_apply]⟩

/-- Augment a powerset transition with a Boolean flag latching permanently once `hit` fires. -/
def flagStep (δ : Finset V → α → Finset V) (hit : Finset V → Bool)
    (s : Finset V × Bool) (a : α) : Finset V × Bool :=
  (δ s.1 a, s.2 || hit (δ s.1 a))

private theorem flag_first (δ : Finset V → α → Finset V) (hit : Finset V → Bool)
    (s : Finset V × Bool) (w : List α) :
    (runFrom (flagStep δ hit) s w).1 = runFrom δ s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- A latched powerset run is determined by its initial bit and the reached summary and latch bit
of each unlatched singleton. -/
theorem flag_codes [DecidableEq V] {δ : Finset V → α → Finset V} (atomic : Atomic δ)
    (hit : Finset V → Bool) (test : ∀ S, hit S = true ↔ ∃ v ∈ S, hit {v} = true) :
    ActionCodes (flagStep δ hit) (V → Finset V × Bool) := by
  classical
  let f := flagStep δ hit
  have hitRun (S : Finset V) (w : List α) : hit (runFrom δ S w) = true ↔
      ∃ v ∈ S, hit (runFrom δ {v} w) = true := by
    constructor
    · intro h
      obtain ⟨b, hb, hhit⟩ := (test _).mp h
      obtain ⟨v, hv, hvb⟩ := (atomic.run _ _ _).mp hb
      exact ⟨v, hv, (test _).mpr ⟨b, hvb, hhit⟩⟩
    · rintro ⟨v, hv, hhit⟩
      obtain ⟨b, hb, ht⟩ := (test _).mp hhit
      exact (test _).mpr ⟨b, (atomic.run _ _ _).mpr ⟨v, hv, hb⟩, ht⟩
  have snoc (s : Finset V × Bool) (w : List α) (a : α) :
      (runFrom f s (w ++ [a])).2 =
        ((runFrom f s w).2 || hit (runFrom δ s.1 (w ++ [a]))) := by
    simp only [runFrom_snoc, f, flagStep, flag_first]
  have flag (S : Finset V) (b : Bool) (w : List α) :
      (runFrom f (S, b) w).2 = true ↔
        b = true ∨ ∃ v ∈ S, (runFrom f ({v}, false) w).2 = true := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      simp only [snoc, Bool.or_eq_true]
      rw [ih, hitRun]
      constructor
      · rintro ((h | ⟨v, hv, h⟩) | ⟨v, hv, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, hv, Or.inl h⟩
        · exact Or.inr ⟨v, hv, Or.inr h⟩
      · rintro (h | ⟨v, hv, h | h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨v, hv, h⟩)
        · exact Or.inr ⟨v, hv, h⟩
  refine ⟨fun g s => (s.1.biUnion fun v => (g v).1,
    s.2 || decide (∃ v ∈ s.1, (g v).2 = true)), fun w => ⟨fun v => runFrom f ({v}, false) w, ?_⟩⟩
  rintro ⟨S, b⟩
  apply Prod.ext
  · ext v
    simp only [mem_biUnion, f, flag_first]
    exact (atomic.run S w v).symm
  · apply Bool.eq_iff_iff.mpr
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using (flag S b w).symm

/-! ## Target automaton and structural unit reader -/

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- Action-code type for `targetDFA`: singleton images under both upper automata plus latch bits. -/
abbrev TargetCode (V W : Type*) := (V → Finset V × Bool) × (W → Finset W)

/-- Word actions of `targetDFA` are encoded by `TargetCode`. -/
theorem target_codes (p : X × Bool) : ActionCodes (targetDFA c φ ψ p).step
    (TargetCode (X × Bool) ((X ⊕ Z) × Bool)) := by
  have f := flag_codes (pstep_atomic (signedSys c φ))
    (fun S => decide (MeetsFlippedFacts c φ S)) (fun S => by
      simpa only [decide_eq_true_eq] using
        meetsFlippedFacts_iff_singleton (c := c) (χ := φ) (S := S))
  apply (f.prod (atomic_codes (pstep_atomic (signedSys c ψ)))).transport
    (Equiv.prodAssoc (Finset (X × Bool)) Bool (Finset ((X ⊕ Z) × Bool)))
  rintro ⟨⟨P, b⟩, R⟩ a
  rfl

variable {c φ ψ} in
/-- The dead sink `none` is absorbing along every word. -/
theorem unitStructuralReader_runFrom_none (p : X × Bool) (w : List (Fin n)) :
    Tuple.runFrom (unitStructuralReader c φ ψ p).step none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

variable {c φ ψ} in
/-- Along any nonempty word, a live state of `unitStructuralReader` tracks `targetDFA` and enters
`none` if and only if its endpoint fails `TargetRootDead`. -/
theorem unitStructuralReader_runFrom_some (p : X × Bool) (S : TargetState X Z)
    {w : List (Fin n)} (hw : w ≠ []) :
    Tuple.runFrom (unitStructuralReader c φ ψ p).step (some (unitEncode S)) w =
      unitGate c ψ ((targetDFA c φ ψ p).runFrom S w) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton u b ih =>
    rw [Tuple.runFrom_snoc, LDFA.runFrom_append]
    change _ = unitGate c ψ ((targetDFA c φ ψ p).step ((targetDFA c φ ψ p).runFrom S u) b)
    by_cases hu : u = []
    · subst hu
      change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm (unitEncode S)) b) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rw [ih hu]
      by_cases hd : TargetRootDead c ψ ((targetDFA c φ ψ p).runFrom S u)
      · rw [unitGate_of_rootDead hd]
        change unitGate c ψ ((targetDFA c φ ψ p).step (unitEncode.symm (unitEncode _)) b) = _
        rw [Equiv.symm_apply_apply]
      · rw [unitGate_of_not_rootDead hd]
        change none = _
        symm
        exact unitGate_of_not_rootDead fun h => hd (reachesForbidden_of_pstep h)

/-- Word actions of `unitStructuralReader` are encoded by `Option TargetCode`: `none` for the empty
word and `some σ` for the gated action of a nonempty word. -/
theorem unit_codes (p : X × Bool) :
    ActionCodes (unitStructuralReader c φ ψ p).step
      (Option (TargetCode (X × Bool) ((X ⊕ Z) × Bool))) := by
  obtain ⟨decode, hdecode⟩ := target_codes c φ ψ p
  refine ⟨fun σ q => σ.elim q fun σ => q.bind fun i =>
    unitGate c ψ (decode σ (unitEncode.symm i)), fun w => ?_⟩
  by_cases hw : w = []
  · subst hw
    exact ⟨none, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ := hdecode w
  refine ⟨some σ, fun q => ?_⟩
  rcases q with _ | i
  · exact (unitStructuralReader_runFrom_none p w).symm
  · have h := unitStructuralReader_runFrom_some (c := c) (φ := φ) (ψ := ψ) p
      (unitEncode.symm i) hw
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    exact congrArg (unitGate c ψ) (hσ _)

/-- Word-action bound `2 ^ ((2v)² + 2v + (2(v+h))²) + 1` for `v` visible and `h` hidden
variables. -/
def unitActionCount (v h : ℕ) : ℕ := 2 ^ ((2 * v) ^ 2 + 2 * v + (2 * (v + h)) ^ 2) + 1

/-- Cardinality of `Option TargetCode`. -/
theorem card_option_targetCode :
    Fintype.card (Option (TargetCode (X × Bool) ((X ⊕ Z) × Bool))) =
      unitActionCount (Fintype.card X) (Fintype.card Z) := by
  simp only [TargetCode, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_finset, Fintype.card_sum, Fintype.card_bool, unitActionCount, ← pow_succ,
    ← pow_mul, ← pow_add]
  congr 2
  ring

/-- `unitStructuralReader` has at most `unitActionCount |X| |Z|` distinct word actions. -/
theorem unit_actionBound (p : X × Bool) :
    ActionBound (unitStructuralReader c φ ψ p).step
      (unitActionCount (Fintype.card X) (Fintype.card Z)) := by
  rw [← card_option_targetCode]
  exact (unit_codes c φ ψ p).actionBound

end DeciENSSE.Core.Mixed
