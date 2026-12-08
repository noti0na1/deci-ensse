import DeciENSSE.Core.Mixed.Extract.Extract
import DeciENSSE.Core.Mixed.Classes.Finite
import DeciENSSE.TopFree

/-! # Counterexample words and their countermodels

Let `φ` be a flat system over visible variables `X` and `ψ` a flat system over `X ⊕ Z`. A
*counterexample word* (`CounterexampleWord`) witnesses the failure of one of the three conditions
(I0), (U), and (II) of `Core.Mixed.existsEntailsT_iff_conditions`:

- For (I0), a word `w` and a signed visible variable `q` with `(q, w)` forced by `ψ` and not by `φ`.
- For (U), a word `w` and a signed visible variable `p` with `(p, w)` live in `φ` and
  `RootDead c ψ p w`.
- For (II), assuming (U) holds, a hole `(u, t)` of the extracted two-word instance of two signed
  visible variables `p` and `q`, viewed as the separated word `u♯t` of length `|u| + |t| + 1`.

Whenever `φ` is satisfiable, a counterexample word certifies that `φ ⊨ ∃ Z. ψ` fails and determines
a countermodel. Its *seeds* (empty or a singleton) generate a least model of `φ` that decodes to a
solution of `φ` (`CounterexampleWord.countermodel`); its *observations* (one or two signed atoms)
hold in that solution and in no assignment extending to a solution of `ψ`
(`CounterexampleWord.observations_no_extension`). Each observation translates to a finite ground
bound (`CounterexampleWord.bounds`), so in every tree class where `φ` is satisfiable the
observations hold in a solution of `φ` in that class (`CounterexampleWord.pinned_countermodels`).
Over `{⊥, f}`, `gadget_countermodel` restricts a countermodel of the guarded systems of
`DeciENSSE.TopFree` to a top-free countermodel of the original systems.

## Main declarations

- `CounterexampleKind`, `CounterexampleWord`, `CounterexampleWord.length`: the three counterexample
  word kinds and their lengths.
- `CounterexampleWord.seeds`, `CounterexampleWord.observations`, `CounterexampleWord.bounds`:
  seeds, observations, and equivalent ground bounds.
- `CounterexampleWord.countermodel`, `CounterexampleWord.observations_no_extension`,
  `CounterexampleWord.pinned_countermodels`: countermodels over arbitrary trees and each tree class.
- `gadget_countermodel`: restriction of guarded countermodels to `{⊥, f}`.
-/

namespace DeciENSSE

open Core.Full Core.Mixed

variable {n : ℕ} {X Z : Type*}

/-- The three kinds of counterexample words, corresponding to conditions (I0), (U), and (II). -/
inductive CounterexampleKind where
  /-- Failure of condition (I0). -/
  | conditionI0
  /-- Failure of condition (U). -/
  | conditionU
  /-- Hole of an extracted instance, witnessing failure of (II) when (U) holds. -/
  | hole

section Certificates

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

/-- A counterexample word for `φ ⊨ ∃ Z. ψ`, indexed by the failing condition. When `φ` is
satisfiable, any counterexample word certifies non-entailment
(`CounterexampleWord.observations_no_extension`). -/
inductive CounterexampleWord (c : Fin n → Bool) (φ : List (LitT n X))
    (ψ : List (LitT n (X ⊕ Z))) : CounterexampleKind → Type _ where
  /-- Failure of (I0): `(q, w)` is forced by `ψ` and not by `φ`. -/
  | ofI0 (q : X × Bool) (w : List (Fin n))
      (forced : (Sum.inl q.1, q.2, w) ∈ leastClosure c ψ)
      (missing : (q.1, q.2, w) ∉ leastClosure c φ) : CounterexampleWord c φ ψ .conditionI0
  /-- Failure of (U): `(p, w)` is live in `φ` and `ψ` derives a forbidden root from it. -/
  | ofU (p : X × Bool) (w : List (Fin n))
      (live : Live c φ (p.1, p.2, w)) (dead : RootDead c ψ p w) :
      CounterexampleWord c φ ψ .conditionU
  /-- Failure of (II) under (U): a hole `(u, t)` of `extractedInstance c φ ψ p q`. -/
  | ofHole (p q : X × Bool) (u t : List (Fin n)) (unit : CondU c φ ψ)
      (hole : (extractedInstance c φ ψ p q).IsHole u t) : CounterexampleWord c φ ψ .hole

namespace CounterexampleWord

variable {k : CounterexampleKind}

/-- Length of a counterexample word; a hole `(u, t)` corresponds to `u♯t`, of length
`|u| + |t| + 1`. -/
def length : CounterexampleWord c φ ψ k → ℕ
  | .ofI0 _ w _ _ => w.length
  | .ofU _ w _ _ => w.length
  | .ofHole _ _ u t _ _ => u.length + t.length + 1

/-- Seed atoms of the countermodel: empty for (I0), the live atom for (U), and the target-word
atom for a hole. -/
def seeds : CounterexampleWord c φ ψ k → Set (Config n X)
  | .ofI0 _ _ _ _ => ∅
  | .ofU p w _ _ => {(p.1, p.2, w)}
  | .ofHole p _ _ t _ _ => {(p.1, p.2, t)}

/-- Observations of the countermodel: one or two signed atoms, asserted (`true`) or denied
(`false`). -/
def observations : CounterexampleWord c φ ψ k → List (Core.Mixed.Observation n X)
  | .ofI0 q w _ _ => [((q.1, q.2, w), false)]
  | .ofU p w _ _ => [((p.1, p.2, w), true)]
  | .ofHole p q u t _ _ => [((p.1, p.2, t), true), ((q.1, q.2, u), false)]

/-- Every counterexample word carries at most two observations. -/
theorem observations_length (w : CounterexampleWord c φ ψ k) :
    w.observations.length ≤ 2 := by
  cases w <;> simp [observations]

/-- The least model `hull c φ w.seeds` above the seeds is a solution of `φ`. -/
theorem hull_model (w : CounterexampleWord c φ ψ k) (hφ : ∃ ρ, SatT c ρ φ) :
    IsSolution c φ (hull c φ w.seeds) := by
  cases w with
  | ofI0 _ _ _ _ => exact isSolution_leastClosure hφ
  | ofU _ _ hl _ => exact isSolution_seedClosure hl
  | ofHole p q u t hU hh =>
    exact isSolution_seedClosure ((extractedInstance_isHole_iff p q hφ hU u t).mp hh).1

/-- All observations hold in every assignment whose configuration set equals `hull c φ w.seeds`. -/
theorem observations_of_configSet (w : CounterexampleWord c φ ψ k)
    (hφ : ∃ ρ, SatT c ρ φ) {ρ : X → Tree n}
    (he : configSet c ρ = hull c φ w.seeds) :
    ∀ o ∈ w.observations, o.Holds c ρ := by
  cases w with
  | ofI0 q w _ hn =>
    simpa [observations, Core.Mixed.Observation.Holds, he, seeds, leastClosure] using hn
  | ofU p w _ _ =>
    simpa [observations, Core.Mixed.Observation.Holds, he, seeds] using
      (subset_hull (c := c) (χ := φ) {(p.1, p.2, w)} (Set.mem_singleton _))
  | ofHole p q u t hU hh =>
    have hn := ((extractedInstance_isHole_iff p q hφ hU u t).mp hh).2.2
    have ha := subset_hull (c := c) (χ := φ) {(p.1, p.2, t)} (Set.mem_singleton _)
    simpa [observations, Core.Mixed.Observation.Holds, he, seeds, seedClosure] using
      And.intro ha hn

/-- No assignment satisfying all observations extends to a solution of `ψ`. -/
theorem observations_no_extension (w : CounterexampleWord c φ ψ k)
    (hφ : ∃ ρ, SatT c ρ φ) {ρ : X → Tree n}
    (ho : ∀ o ∈ w.observations, o.Holds c ρ) :
    ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
  rintro ⟨σ, hσ⟩
  have hs := (sat_iff_isSolution _).mp hσ
  cases w with
  | ofI0 q w hf _ =>
    have hd : (q.1, q.2, w) ∉ configSet c ρ := ho ((q.1, q.2, w), false) (by simp [observations])
    exact hd (leastClosure_subset hs hf)
  | ofU p w _ hd =>
    have ha : (p.1, p.2, w) ∈ configSet c ρ := ho ((p.1, p.2, w), true) (by simp [observations])
    obtain ⟨a, hn, hr⟩ := (rootDead_iff_reach_forbiddenRoot c ψ p w).mp hd
    exact hs.avoids (hr.mem_of_closed hs.closed ha) hn
  | ofHole p q u t hU hh =>
    have ha : (p.1, p.2, t) ∈ configSet c ρ := ho ((p.1, p.2, t), true) (by simp [observations])
    have hb : (q.1, q.2, u) ∉ configSet c ρ := ho ((q.1, q.2, u), false) (by simp [observations])
    have hm := ((extractedInstance_isHole_iff p q hφ hU u t).mp hh).2.1
    exact hb ((moves_reach hm).mem_of_closed hs.closed ha)

/-- **Arbitrary-tree countermodel.** When `φ` is satisfiable, `hull c φ w.seeds` decodes to a
solution of `φ` realizing all observations and admitting no extension to a solution of `ψ`. -/
theorem countermodel (w : CounterexampleWord c φ ψ k) (hφ : ∃ ρ, SatT c ρ φ) :
    ∃ ρ, SatT c ρ φ ∧ configSet c ρ = hull c φ w.seeds ∧
      (∀ o ∈ w.observations, o.Holds c ρ) ∧
      ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
  obtain ⟨ρ, hs, he⟩ := isSolution_iff_assignment.mp (w.hull_model hφ)
  have ho := w.observations_of_configSet hφ he
  exact ⟨ρ, hs, he, ho, w.observations_no_extension hφ ho⟩

/-- Finite ground bounds equivalent to the observations of `w`. -/
def bounds (w : CounterexampleWord c φ ψ k) : List (GroundBound n X) :=
  w.observations.map (Core.Mixed.Observation.bound c)

/-- The ground bounds hold if and only if the observations hold. -/
theorem bounds_iff (w : CounterexampleWord c φ ψ k) (ρ : X → Tree n) :
    (∀ b ∈ w.bounds, b.Holds c ρ) ↔ ∀ o ∈ w.observations, o.Holds c ρ := by
  simp only [bounds, List.forall_mem_map, observation_bound_mixed]

/-- In any class admitting ground-bound realization for `φ`, the ground bounds hold in some
class-`C` solution of `φ` and preclude any extension to a solution of `ψ`. -/
theorem pinned_countermodels_of_realization (w : CounterexampleWord c φ ψ k)
    (hφ : ∃ ρ, SatT c ρ φ) {C : Tree n → Prop} (hC : BoundRealization C c φ) :
    (∃ ρ, (∀ x, C (ρ x)) ∧ SatT c ρ φ ∧ ∀ b ∈ w.bounds, b.Holds c ρ) ∧
      (∀ ρ, (∀ x, C (ρ x)) → SatT c ρ φ →
        (∀ b ∈ w.bounds, b.Holds c ρ) → ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ) := by
  obtain ⟨ρ, hs, _, ho, _⟩ := w.countermodel hφ
  exact ⟨hC w.bounds ⟨ρ, hs, (w.bounds_iff ρ).mpr ho⟩,
    fun ρ _ _ hb => w.observations_no_extension hφ ((w.bounds_iff ρ).mp hb)⟩

/-- **Countermodels in each tree class.** If `φ` is satisfiable in tree class `D`, the ground
bounds of `w` hold in some solution of `φ` in `D`, and no solution of `φ` in `D` satisfying them
extends to a solution of `ψ`. -/
theorem pinned_countermodels (w : CounterexampleWord c φ ψ k) (D : TreeClass)
    (hφ : SatisfiableIn D.Contains c φ) :
    (∃ ρ, (∀ x, D.Contains (ρ x)) ∧ SatT c ρ φ ∧ ∀ b ∈ w.bounds, b.Holds c ρ) ∧
      (∀ ρ, (∀ x, D.Contains (ρ x)) → SatT c ρ φ →
        (∀ b ∈ w.bounds, b.Holds c ρ) → ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ) := by
  have hs : ∃ ρ, SatT c ρ φ := by obtain ⟨ρ, _, hρ⟩ := hφ; exact ⟨ρ, hρ⟩
  apply w.pinned_countermodels_of_realization hs
  cases D with
  | arbitrary =>
    rintro B ⟨ρ, hρ, hb⟩
    exact ⟨ρ, fun _ => trivial, hρ, hb⟩
  | regular => exact regular_bound_realization c φ
  | finite => exact finite_bound_realization c φ hφ

end CounterexampleWord

end Certificates

/-- **Countermodels over `{⊥, f}`.** In any tree class `C` with common guards, a solution `ρ` in
`C` of the guarded antecedent `φ♮` with no `C`-extension to `ψ♮` restricts to a top-free solution
of `φ` in `C` with no top-free `C`-extension to `ψ`. -/
theorem gadget_countermodel {C : Tree n → Prop} (hC : TopFree.HasGuards C)
    {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z} (hzs : ∀ z, z ∈ zs)
    (φ₀ : List (LitT n X)) (ψ₀ : List (LitT n (X ⊕ Z)))
    (ρ : Option X → Tree n) (hρ : ∀ x, C (ρ x))
    (hs : SatT (fun _ => false) ρ (TopFree.gadgetAnte xs φ₀))
    (hne : ¬ ∃ σ, (∀ z, C (σ z)) ∧
      SatT (fun _ => false) (Sum.elim ρ σ) (TopFree.gadgetCons zs ψ₀)) :
    (∀ x, TopFree (ρ (some x)) ∧ C (ρ (some x))) ∧
      SatT (fun _ => false) (ρ ∘ some) φ₀ ∧
      ¬ ∃ σ, (∀ z, TopFree (σ z) ∧ C (σ z)) ∧
        SatT (fun _ => false) (Sum.elim (ρ ∘ some) σ) ψ₀ := by
  obtain ⟨hφ, hg⟩ := (TopFree.satT_gadgetAnte hxs φ₀ ρ).mp hs
  refine ⟨fun x => ⟨hg.topFree x, hρ _⟩, hφ, ?_⟩
  rintro ⟨σ, hσ, ht⟩
  have : Finite Z := TopFree.finite_of_forall_mem hzs
  obtain ⟨y, hyC, hy⟩ := hC.guard σ hσ
  exact hne ⟨TopFree.withGuard σ y, TopFree.withGuard_mem (fun z => (hσ z).2) hyC,
    (TopFree.satT_gadgetCons hzs ψ₀ ρ _).mpr ⟨ht, hy⟩⟩

end DeciENSSE
