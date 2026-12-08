import DeciENSSE.Bounds
import DeciENSSE.Certificate

/-! # Short counterexample words

This module combines the counterexample words of `DeciENSSE.Certificate` with the length bounds of
`DeciENSSE.Bounds`. Let `φ` be a flat system over visible variables `X` and `ψ` a flat system over
`X ⊕ Z`, with total variable count `s = |X| + |Z|`, and let `D` be one of the three tree classes.
If both systems are satisfiable in `D` and `φ ⊨ ∃ Z. ψ` fails in `D`, then:

- Over `{⊥, f, ⊤}` at any variance, `(φ, ψ)` has a counterexample word of length at most
  `2 ^ Bounds.wordExponent s = 2 ^ (2^11 * (s + 1)^4)` (`exists_short_counterexampleWord`), and
  every counterexample word yields at most two visible observations satisfied by a solution of `φ`
  in `D` and by no assignment extending to `ψ` (`CounterexampleWord.countermodels_in`).
- Over `{⊥, f}` with `f` covariant, the guarded systems `(φ♮, ψ♮)` of `DeciENSSE.TopFree` have a
  counterexample word of length at most `2 ^ Bounds.wordExponent (s + 2) = 2 ^ (2^11 * (s + 3)^4)`
  (`exists_short_counterexampleWord_gadget`), and every such counterexample word yields a top-free
  solution of `φ` in `D` with no top-free extension in `D` to `ψ`
  (`CounterexampleWord.gadget_countermodels`).

`CounterexampleWord.length` includes the separator of a hole word `u♯t`. For systems satisfiable
in `D`, entailment in `D` coincides with arbitrary-tree entailment
(`TreeClass.existsEntailsTIn_iff`).

## Main declarations

- `TreeClass.existsEntailsTIn_iff`: equivalence of class-`D` and arbitrary-tree entailment for
  systems satisfiable in `D`.
- `CounterexampleWord.exists_conditionI0_iff`, `CounterexampleWord.exists_conditionU_iff`,
  `CounterexampleWord.exists_hole_iff`: characterizations of the three counterexample word kinds.
- `CounterexampleWord.exists_short_conditionI0`, `CounterexampleWord.exists_short_conditionU`,
  `CounterexampleWord.exists_short_hole`: short witnesses for each failing condition.
- `CounterexampleWord.isEmpty`: absence of counterexample words when `X` is empty.
- `exists_short_counterexampleWord_of_not_existsEntailsT`, `exists_short_counterexampleWord`,
  `CounterexampleWord.countermodels_in`: unified short counterexample words and countermodels.
- `TopFree.satisfiableIn_gadgetAnte`, `TopFree.satisfiableIn_gadgetCons`,
  `exists_short_counterexampleWord_gadget`, `CounterexampleWord.gadget_countermodels`: guarded
  counterexample words and top-free countermodels over `{⊥, f}`.
-/

namespace DeciENSSE

open Core.Full Core.Mixed Bounds

variable {n : ℕ}

/-! ## The three tree classes -/

namespace TreeClass

/-- Any solution in a tree class is an arbitrary-tree solution. -/
theorem satisfiable {V : Type*} {D : TreeClass} {c : Fin n → Bool}
    {χ : List (LitT n V)} (h : SatisfiableIn D.Contains c χ) : ∃ ρ, SatT c ρ χ := by
  obtain ⟨ρ, -, hρ⟩ := h
  exact ⟨ρ, hρ⟩

/-- For systems satisfiable in tree class `D`, entailment in `D` coincides with entailment over
arbitrary trees. -/
theorem existsEntailsTIn_iff {X Z : Type*} [Fintype X] [Fintype Z] (D : TreeClass)
    {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (hφ : SatisfiableIn D.Contains c φ) (hψ : SatisfiableIn D.Contains c ψ) :
    ExistsEntailsTIn D.Contains c φ ψ ↔ ExistsEntailsT c φ ψ := by
  cases D with
  | arbitrary => exact Iff.rfl
  | regular =>
    exact (TreeClass.regular.existsEntailsTIn_iff_presentation c φ ψ).trans
      (existsEntailsTReg_iff_existsEntailsT c φ ψ)
  | finite =>
    refine (TreeClass.finite.existsEntailsTIn_iff_presentation c φ ψ).trans
      ((existsEntailsTFin_iff_not_satFin_or c φ ψ).trans ?_)
    exact ⟨fun h => (h.resolve_left (not_not.mpr hφ)).2, fun h => Or.inr ⟨hψ, h⟩⟩

end TreeClass

/-! ## Guarded satisfiability over `{⊥, f}` -/

namespace TopFree

variable {X Z : Type*}

/-- If `φ` has a top-free solution in a class with common guards, then `φ♮` has a solution in the
class. -/
theorem satisfiableIn_gadgetAnte {C : Tree n → Prop} (hC : HasGuards C) {xs : List X}
    (hxs : ∀ x, x ∈ xs) (φ : List (LitT n X))
    (h : SatisfiableIn (fun t => TopFree t ∧ C t) (fun _ => false) φ) :
    SatisfiableIn C (fun _ => false) (gadgetAnte xs φ) := by
  obtain ⟨ρ, hρ, hs⟩ := h
  have : Finite X := finite_of_forall_mem hxs
  obtain ⟨y, hyC, hy⟩ := hC.guard ρ hρ
  exact ⟨withGuard ρ y, withGuard_mem (fun x => (hρ x).2) hyC,
    (satT_gadgetAnte hxs φ _).mpr ⟨hs, hy⟩⟩

/-- If `ψ` has a top-free solution in a class with common guards, then `ψ♮` has a solution in the
class. -/
theorem satisfiableIn_gadgetCons {C : Tree n → Prop} (hC : HasGuards C) {zs : List Z}
    (hzs : ∀ z, z ∈ zs) (ψ : List (LitT n (X ⊕ Z)))
    (h : SatisfiableIn (fun t => TopFree t ∧ C t) (fun _ => false) ψ) :
    SatisfiableIn C (fun _ => false) (gadgetCons zs ψ) := by
  obtain ⟨τ, hτ, hs⟩ := h
  have : Finite Z := finite_of_forall_mem hzs
  obtain ⟨y, hyC, hy⟩ := hC.guard (τ ∘ .inr) fun z => hτ _
  refine ⟨Sum.elim (withGuard (τ ∘ .inl) y) (withGuard (τ ∘ .inr) y), ?_,
    (satT_gadgetCons hzs ψ _ _).mpr ⟨?_, hy⟩⟩
  · rintro (o | o)
    exacts [withGuard_mem (fun x => (hτ _).2) hyC o, withGuard_mem (fun z => (hτ _).2) hyC o]
  · simpa only [withGuard_some, Sum.elim_comp_inl_inr] using hs

end TopFree

section ShortWords

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

/-! ## The three kinds of counterexample words -/

namespace CounterexampleWord

/-- The seed set of an (I0)-word is empty, so its hull is `leastClosure c φ`. -/
@[simp] theorem hull_ofI0 (q : X × Bool) (w : List (Fin n))
    (hf : (Sum.inl q.1, q.2, w) ∈ leastClosure c ψ) (hn : (q.1, q.2, w) ∉ leastClosure c φ) :
    hull c φ (ofI0 q w hf hn).seeds = leastClosure c φ := rfl

/-- The hull of a (U)-word `(p, w)` is `seedClosure c φ (p, w)`. -/
@[simp] theorem hull_ofU (p : X × Bool) (w : List (Fin n)) (hl : Live c φ (p.1, p.2, w))
    (hd : RootDead c ψ p w) :
    hull c φ (ofU p w hl hd).seeds = seedClosure c φ (p.1, p.2, w) := rfl

/-- The hull of a hole word `u♯t` for `(p, q)` is `seedClosure c φ (p, t)`. -/
@[simp] theorem hull_ofHole (p q : X × Bool) (u t : List (Fin n)) (hU : CondU c φ ψ)
    (hh : (extractedInstance c φ ψ p q).IsHole u t) :
    hull c φ (ofHole p q u t hU hh).seeds = seedClosure c φ (p.1, p.2, t) := rfl

/-- **(I0)-words.** An (I0)-word of length `L` is a word `w` of length `L` with
`(q, w) ∈ leastClosure c ψ` and `(q, w) ∉ leastClosure c φ` for some signed visible variable `q`. -/
theorem exists_conditionI0_iff (L : ℕ) :
    (∃ w : CounterexampleWord c φ ψ .conditionI0, w.length = L) ↔
      ∃ q : X × Bool, ∃ w : List (Fin n), w.length = L ∧
        (Sum.inl q.1, q.2, w) ∈ leastClosure c ψ ∧ (q.1, q.2, w) ∉ leastClosure c φ := by
  constructor
  · rintro ⟨w, rfl⟩
    cases w with
    | ofI0 q w hf hn => exact ⟨q, w, rfl, hf, hn⟩
  · rintro ⟨q, w, rfl, hf, hn⟩
    exact ⟨.ofI0 q w hf hn, rfl⟩

/-- **(U)-words.** A (U)-word of length `L` is a word `w` of length `L` such that `(p, w)` is
live in `φ` and `RootDead c ψ p w` holds for some signed visible variable `p`. -/
theorem exists_conditionU_iff (L : ℕ) :
    (∃ w : CounterexampleWord c φ ψ .conditionU, w.length = L) ↔
      ∃ p : X × Bool, ∃ w : List (Fin n), w.length = L ∧
        Live c φ (p.1, p.2, w) ∧ RootDead c ψ p w := by
  constructor
  · rintro ⟨w, rfl⟩
    cases w with
    | ofU p w hl hd => exact ⟨p, w, rfl, hl, hd⟩
  · rintro ⟨p, w, rfl, hl, hd⟩
    exact ⟨.ofU p w hl hd, rfl⟩

/-- **Hole words.** A hole word of length `L` exists if and only if (U) holds and some extracted
instance has a hole `(u, t)` with `|u| + |t| + 1 = L`. -/
theorem exists_hole_iff (L : ℕ) :
    (∃ w : CounterexampleWord c φ ψ .hole, w.length = L) ↔
      CondU c φ ψ ∧ ∃ p q : X × Bool, ∃ u t : List (Fin n),
        u.length + t.length + 1 = L ∧ (extractedInstance c φ ψ p q).IsHole u t := by
  constructor
  · rintro ⟨w, rfl⟩
    cases w with
    | ofHole p q u t hU hh => exact ⟨hU, p, q, u, t, rfl, hh⟩
  · rintro ⟨hU, p, q, u, t, rfl, hh⟩
    exact ⟨.ofHole p q u t hU hh, rfl⟩

/-- Every counterexample word mentions at least one visible variable. -/
theorem nonempty_var {k : CounterexampleKind} (w : CounterexampleWord c φ ψ k) :
    Nonempty X := by
  cases w with
  | ofI0 q => exact ⟨q.1⟩
  | ofU p => exact ⟨p.1⟩
  | ofHole p => exact ⟨p.1⟩

/-- Without visible variables, no counterexample word exists. -/
theorem isEmpty [IsEmpty X] {k : CounterexampleKind} : IsEmpty (CounterexampleWord c φ ψ k) :=
  ⟨fun w => isEmptyElim (Classical.choice w.nonempty_var)⟩

/-- **Short (I0)-words.** If (I0) fails, some (I0)-word has length strictly less than
`2 ^ (2v + 2s + 2)`. -/
theorem exists_short_conditionI0 (h : ¬ CondI0 c φ ψ) :
    ∃ w : CounterexampleWord c φ ψ .conditionI0,
      w.length < 2 ^ (2 * Fintype.card X + 2 * (Fintype.card X + Fintype.card Z) + 2) := by
  obtain ⟨q, u, hu, hf, hn⟩ := (not_condI0_iff_short c φ ψ).mp h
  exact ⟨.ofI0 q u hf hn, hu⟩

/-- **Short (U)-words.** If `φ` is satisfiable and (U) fails, some (U)-word has length at most
`unitBound |X| |Z|`. -/
theorem exists_short_conditionU (hφ : ∃ ρ, SatT c ρ φ) (h : ¬ CondU c φ ψ) :
    ∃ w : CounterexampleWord c φ ψ .conditionU,
      w.length ≤ unitBound (Fintype.card X) (Fintype.card Z) := by
  obtain ⟨p, u, hu, hl, hd⟩ := (not_condU_iff_short c φ ψ hφ).mp h
  exact ⟨.ofU p u hl hd, hu⟩

/-- **Short hole words.** If `φ` is satisfiable, (U) holds, and (II) fails, some hole word has
length at most `2 ^ extractedHoleExponent |X| |Z| + 1`. -/
theorem exists_short_hole (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ) (hII : ¬ CondII c φ ψ) :
    ∃ w : CounterexampleWord c φ ψ .hole,
      w.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) + 1 := by
  obtain ⟨p, q, u, t, hh, hb⟩ := exists_short_extracted_hole_of_not_condII c φ ψ hφ hU hII
  exact ⟨.ofHole p q u t hU hh, Nat.add_le_add_right hb 1⟩

end CounterexampleWord

/-! ## The full signature `{⊥, f, ⊤}` -/

/-- **Short counterexample words over arbitrary trees.** If `φ` and `ψ` are satisfiable and
`φ ⊭ ∃ Z. ψ`, then `(φ, ψ)` has a counterexample word of length at most
`2 ^ wordExponent (|X| + |Z|)`. -/
theorem exists_short_counterexampleWord_of_not_existsEntailsT (hφ : ∃ ρ, SatT c ρ φ)
    (hψ : ∃ ρ, SatT c ρ ψ) (h : ¬ ExistsEntailsT c φ ψ) :
    ∃ k, ∃ w : CounterexampleWord c φ ψ k,
      w.length ≤ 2 ^ wordExponent (Fintype.card X + Fintype.card Z) := by
  rw [existsEntailsT_iff_conditions hφ hψ] at h
  by_cases hI : CondI0 c φ ψ
  · by_cases hU : CondU c φ ψ
    · obtain ⟨w, hw⟩ := CounterexampleWord.exists_short_hole hφ hU fun hII => h ⟨hI, hU, hII⟩
      exact ⟨_, w, hw.trans (two_pow_extractedHoleExponent_succ_le _ _)⟩
    · obtain ⟨w, hw⟩ := CounterexampleWord.exists_short_conditionU hφ hU
      exact ⟨_, w, hw.trans (unitBound_le_wordExponent _ _)⟩
  · obtain ⟨w, hw⟩ := CounterexampleWord.exists_short_conditionI0 hI
    exact ⟨_, w, hw.le.trans (Nat.pow_le_pow_right (by norm_num) (condI0_exponent_le _ _))⟩

/-- **Short counterexample words.** For any tree class `D`, if `φ` and `ψ` are satisfiable in `D`
and `φ ⊭ ∃ Z. ψ` in `D`, then `(φ, ψ)` has a counterexample word of length at most
`2 ^ wordExponent (|X| + |Z|)`, independently of arity and variance. -/
theorem exists_short_counterexampleWord (D : TreeClass)
    (hφ : SatisfiableIn D.Contains c φ) (hψ : SatisfiableIn D.Contains c ψ)
    (h : ¬ ExistsEntailsTIn D.Contains c φ ψ) :
    ∃ k, ∃ w : CounterexampleWord c φ ψ k,
      w.length ≤ 2 ^ wordExponent (Fintype.card X + Fintype.card Z) :=
  exists_short_counterexampleWord_of_not_existsEntailsT (TreeClass.satisfiable hφ)
    (TreeClass.satisfiable hψ) fun he => h ((D.existsEntailsTIn_iff hφ hψ).mpr he)

/-- **Counterexample words determine countermodels.** If `φ` is satisfiable in `D`, every
counterexample word provides at most two visible observations satisfied by some solution of `φ` in
`D` and by no assignment extending to a solution of `ψ`. -/
theorem CounterexampleWord.countermodels_in {k : CounterexampleKind}
    (w : CounterexampleWord c φ ψ k) (D : TreeClass)
    (hφ : SatisfiableIn D.Contains c φ) :
    w.observations.length ≤ 2 ∧
      (∃ ρ, (∀ x, D.Contains (ρ x)) ∧ SatT c ρ φ ∧ ∀ o ∈ w.observations, o.Holds c ρ) ∧
      ∀ ρ, (∀ o ∈ w.observations, o.Holds c ρ) → ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
  obtain ⟨⟨ρ, hD, hs, hb⟩, -⟩ := w.pinned_countermodels D hφ
  exact ⟨w.observations_length, ⟨ρ, hD, hs, (w.bounds_iff ρ).mp hb⟩,
    fun _ ho => w.observations_no_extension (TreeClass.satisfiable hφ) ho⟩

/-! ## The top-free signature `{⊥, f}` -/

/-- **Short counterexample words over `{⊥, f}`.** When `f` is covariant and both systems have
top-free solutions in `D` while top-free entailment fails in `D`, the guarded systems `(φ♮, ψ♮)`
admit a counterexample word of length at most `2 ^ wordExponent (|X| + |Z| + 2)`. -/
theorem exists_short_counterexampleWord_gadget (D : TreeClass) {xs : List X}
    (hxs : ∀ x, x ∈ xs) {zs : List Z} (hzs : ∀ z, z ∈ zs)
    (hφ : SatisfiableIn (fun t => TopFree t ∧ D.Contains t) (fun _ => false) φ)
    (hψ : SatisfiableIn (fun t => TopFree t ∧ D.Contains t) (fun _ => false) ψ)
    (h : ¬ ExistsEntailsTIn (fun t => TopFree t ∧ D.Contains t) (fun _ => false) φ ψ) :
    ∃ k, ∃ w : CounterexampleWord (fun _ => false) (TopFree.gadgetAnte xs φ)
        (TopFree.gadgetCons zs ψ) k,
      w.length ≤ 2 ^ wordExponent (Fintype.card X + Fintype.card Z + 2) := by
  obtain ⟨k, w, hw⟩ := exists_short_counterexampleWord D
    (TopFree.satisfiableIn_gadgetAnte D.hasGuards hxs φ hφ)
    (TopFree.satisfiableIn_gadgetCons D.hasGuards hzs ψ hψ)
    fun he => h ((TopFree.existsEntailsTIn_iff_gadget D.hasGuards hxs hzs φ ψ).mpr he)
  exact ⟨k, w, hw.trans_eq (by rw [wordExponent_gadget])⟩

/-- **Guarded counterexample words determine top-free countermodels.** When `f` is covariant and
`φ` has a top-free solution in `D`, every counterexample word of `(φ♮, ψ♮)` yields a top-free
solution of `φ` in `D` with no top-free extension in `D` to a solution of `ψ`. -/
theorem CounterexampleWord.gadget_countermodels {k : CounterexampleKind}
    {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z} (hzs : ∀ z, z ∈ zs)
    (w : CounterexampleWord (fun _ => false) (TopFree.gadgetAnte xs φ)
      (TopFree.gadgetCons zs ψ) k) (D : TreeClass)
    (hφ : SatisfiableIn (fun t => TopFree t ∧ D.Contains t) (fun _ => false) φ) :
    (∃ ρ : X → Tree n, (∀ x, TopFree (ρ x) ∧ D.Contains (ρ x)) ∧ SatT (fun _ => false) ρ φ ∧
      ¬ ∃ σ, (∀ z, TopFree (σ z) ∧ D.Contains (σ z)) ∧
        SatT (fun _ => false) (Sum.elim ρ σ) ψ) ∧
      ∀ ρ : Option X → Tree n, (∀ x, D.Contains (ρ x)) →
        SatT (fun _ => false) ρ (TopFree.gadgetAnte xs φ) →
        (∀ b ∈ w.bounds, b.Holds (fun _ => false) ρ) →
        (∀ x, TopFree (ρ (some x)) ∧ D.Contains (ρ (some x))) ∧
          SatT (fun _ => false) (ρ ∘ some) φ ∧
          ¬ ∃ σ, (∀ z, TopFree (σ z) ∧ D.Contains (σ z)) ∧
            SatT (fun _ => false) (Sum.elim (ρ ∘ some) σ) ψ := by
  have hp := w.pinned_countermodels D (TopFree.satisfiableIn_gadgetAnte D.hasGuards hxs φ hφ)
  have hr : ∀ ρ : Option X → Tree n, (∀ x, D.Contains (ρ x)) →
      SatT (fun _ => false) ρ (TopFree.gadgetAnte xs φ) →
      (∀ b ∈ w.bounds, b.Holds (fun _ => false) ρ) →
      (∀ x, TopFree (ρ (some x)) ∧ D.Contains (ρ (some x))) ∧
        SatT (fun _ => false) (ρ ∘ some) φ ∧
        ¬ ∃ σ, (∀ z, TopFree (σ z) ∧ D.Contains (σ z)) ∧
          SatT (fun _ => false) (Sum.elim (ρ ∘ some) σ) ψ := fun ρ hD hs hb =>
    gadget_countermodel D.hasGuards hxs hzs φ ψ ρ hD hs
      fun ⟨σ, _, hσ⟩ => hp.2 ρ hD hs hb ⟨σ, hσ⟩
  obtain ⟨ρ, hD, hs, hb⟩ := hp.1
  obtain ⟨h₁, h₂, h₃⟩ := hr ρ hD hs hb
  exact ⟨⟨ρ ∘ some, h₁, h₂, h₃⟩, hr⟩

end ShortWords

end DeciENSSE
