import Mathlib.Algebra.BigOperators.Fin
import DeciENSSE.Core.Mixed.Extract.HoleBound.Monitor
import DeciENSSE.Core.Mixed.Extract.HoleBound.ExtractedDepth
import DeciENSSE.Core.Words.Marked.Refinement

/-! # Recovering an extracted hole from a marked refinement

Running the marked descent on `table c φ ψ p q` refines a bounded-depth hole `(u, t)` into a short
pair `(u', t')` whose visited states, cut comparisons, and endpoints all occur in `(u, t)` with the
same states, while retaining the aligned head-event pair. Any such refinement is again a hole with
the same spine endpoint (`hole_of_refines`), yielding the shortening bound `shorten_of_depth`.

## Main declarations

- `hole_of_refines`: a refinement carrying a head event is a hole with the same spine endpoint.
- `shorten_of_depth`: bounded-depth extracted holes shorten within `actionLengthBound`.
-/

namespace DeciENSSE.Core.Mixed.HoleBound

open Core Core.Full Core.Words Core.Mixed Tuple Tuple.Readers Tuple.Holes.Trie
open Core.Words.Marked (pair pair_zero pair_one exists_eq_pair lift_comparison
  actionLengthBound exists_marked_refinement_of_actions)

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
variable (p q : X × Bool)

/-- Any pair `(u', t')` refining an extracted hole `(u, t)` and carrying a head event is itself a
hole with the same spine endpoint. -/
theorem hole_of_refines {u t u' t' : Word (Fin n)}
    (hole : (extractedInstance c φ ψ p q).IsHole u t)
    (ref : Refines (table c φ ψ p q) (pair u' t') (pair u t))
    (head : (extractedInstance c φ ψ p q).HasHeadEvent u' t') :
    let I := extractedInstance c φ ψ p q
    I.IsHole u' t' ∧ I.A.run u' = I.A.run u := by
  let I := extractedInstance c φ ψ p q
  obtain ⟨safe, js, noCross, _, noSelf⟩ := hole
  have eqS := equal_cuts c φ ψ p q (U := pair u' t') (W := pair u t) (i := 0) (j := 0)
    (ref.endpoint 0)
  have eqT := equal_cuts c φ ψ p q (U := pair u' t') (W := pair u t) (i := 1) (j := 1)
    (ref.endpoint 1)
  have spineEnd : I.A.run u' = I.A.run u := by simpa [pair, LDFA.atCut] using eqS.1
  have targetEnd : I.B.run t' = I.B.run t := by simpa [pair, LDFA.atCut] using eqT.2.2.1
  have rej : I.B.run t ∈ I.rej :=
    (targetDFA_rej p t).mpr ((extractedInstance_firstRej_isSome p q t).mp js)
  have js' : (I.firstRej t').isSome = true :=
    (extractedInstance_firstRej_isSome p q t').mpr ((targetDFA_rej p t').mp (targetEnd ▸ rej))
  refine ⟨⟨?_, js', ?_, head, ?_⟩, spineEnd⟩
  · apply I.safeFrom_iff.mpr
    intro s hs
    obtain ⟨s₀, hs₀, eq⟩ := ref.visit 0 s hs
    have state := (equal_cuts c φ ψ p q eq).1
    change I.A.atCut u' s ∉ I.bad
    rw [show I.A.atCut u' s = I.A.atCut u s₀ from state]
    exact I.safeFrom_iff.mp safe s₀ hs₀
  · rintro s _ e _ ⟨⟨hs, he, hp⟩, _, hadm⟩
    obtain ⟨s₀, hs₀, e₀, he₀, hp₀, eqs, eqe⟩ := lift_comparison ref 0 1 hs he hp
    have sp : I.A.atCut u' s = I.A.atCut u s₀ := (equal_cuts c φ ψ p q eqs).1
    have tg : I.B.atCut t' e = I.B.atCut t e₀ := (equal_cuts c φ ψ p q eqe).2.2.1
    have hadm₀ : (I.A.atCut u s₀, I.B.atCut t e₀) ∈ I.admit := sp ▸ tg ▸ hadm
    exact noCross s₀ hs₀ e₀ he₀ ((extractedInstance_event_at_iff p q js s₀ e₀).mpr
      ⟨he₀, hs₀, hp₀, (extractedInstance_admit_iff p q u t s₀ e₀).mp hadm₀⟩)
  · rintro s _ e _ ⟨_, ⟨hs, he, hp⟩, _, hadm⟩
    obtain ⟨s₀, hs₀, e₀, he₀, hp₀, eqs, eqe⟩ := lift_comparison ref 1 1 hs he hp
    have st : I.B.atCut t' s = I.B.atCut t s₀ := (equal_cuts c φ ψ p q eqs).2.2.1
    have tg : I.B.atCut t' e = I.B.atCut t e₀ := (equal_cuts c φ ψ p q eqe).2.2.1
    have hadm₀ : (I.B.atCut t s₀, I.B.atCut t e₀) ∈ I.selfAdmit := st ▸ tg ▸ hadm
    have hg := (targetDFA_selfAdmit (c := c) (φ := φ) (ψ := ψ) p t s₀ e₀).mp hadm₀
    have ne := self_admit_ne hg
    have ordered : s₀ < e₀ := by
      have hl := hp₀.length_le
      change s₀ ≤ t.length at hs₀
      change e₀ ≤ t.length at he₀
      change (t.drop e₀).length ≤ (t.drop s₀).length at hl
      simp only [List.length_drop] at hl
      omega
    exact noSelf s₀ hs₀ e₀ he₀
      ((extractedInstance_selfEvent_at_iff p q js s₀ e₀).mpr ⟨ordered, he₀, hp₀, hg⟩)

/-- Every extracted hole of tuple depth at most `d` shortens to a hole with the same spine endpoint
and total length at most `actionLengthBound (2 ^ stateBits) (2 ^ actionBits) d`. -/
theorem shorten_of_depth {u t : Word (Fin n)} (hole : (extractedInstance c φ ψ p q).IsHole u t)
    {d : ℕ} (depth : ∀ x, (Holes.restLengths (pair u t) Finset.univ x).card ≤ d) :
    let I := extractedInstance c φ ψ p q
    ∃ u' t', I.IsHole u' t' ∧ I.A.run u' = I.A.run u ∧
      u'.length + t'.length ≤ actionLengthBound (2 ^ stateBits (Fintype.card X) (Fintype.card Z))
        (2 ^ actionBits (Fintype.card X) (Fintype.card Z)) d := by
  let I := extractedInstance c φ ψ p q
  obtain ⟨s, _, e, _, align, heads⟩ := hole.hasHead
  obtain ⟨U, ref, marks, bound⟩ := exists_marked_refinement_of_actions (table c φ ψ p q) (pair u t)
    depth (extracted_actionBound c φ ψ p q) (i := 0) (j := 1) s e align.drop_eq
  obtain ⟨u', t', rfl⟩ := exists_eq_pair U
  obtain ⟨s', hs', e', he', rest, eqs, eqe⟩ := marks
  have sp : I.A'.atCut u' s' = I.A'.atCut u s := (equal_cuts c φ ψ p q eqs).2.1
  have tg : I.B'.atCut t' e' = I.B'.atCut t e := (equal_cuts c φ ψ p q eqe).2.2.2
  obtain ⟨hh, endpoint⟩ := hole_of_refines p q hole ref
    ⟨s', hs', e', he', ⟨hs', he', rest⟩, sp ▸ tg ▸ heads⟩
  exact ⟨u', t', hh, endpoint, by
    simpa only [totalLength, Fin.sum_univ_two, Fintype.card_fin, card_state, pair_zero,
      pair_one] using bound⟩

end DeciENSSE.Core.Mixed.HoleBound
