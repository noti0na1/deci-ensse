import DeciENSSE.Core.Mixed.Extract.Extract
import DeciENSSE.Core.Mixed.Extract.HoleBound.Depth
import DeciENSSE.Core.Words.Marked.Extension

/-! # Tuple depth at a dead end of the extracted spine

Any mortal hole of an extracted instance extends by a common safe suffix to a hole whose spine
ends at a safe dead end (`Marked.exists_deadEnd_hole`). At a safe dead end, `pair_depth_le` charges
all comparable suffix lengths to signed variables, bounding the tuple depth linearly by
`depthBound v h = 2v + 2(v + h) + 1` (`extracted_deadEnd_depth`).

## Main declarations

- `depthBound`: linear tuple-depth bound `2v + 2(v + h) + 1`.
- `extracted_deadEnd_depth`: linear depth bound for dead-end extracted holes.
- `exists_linear_depth_hole`: extending any mortal extracted hole to a linear-depth dead-end hole.
-/

namespace DeciENSSE.Core.Mixed.HoleBound

open Core.Words.Marked (exists_deadEnd_hole)
open Core Core.Full Core.Words Core.Mixed Tuple Finset
open Core.Automata (pstep_atomic qstep_atomic)

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
variable (p q : X × Bool)

/-- Linear tuple-depth bound `2v + 2(v + h) + 1` in the visible and hidden variable counts. -/
def depthBound (v h : ℕ) : ℕ := 2 * v + 2 * (v + h) + 1

/-- Every extracted hole whose spine ends at a safe dead end has tuple depth at most
`depthBound |X| |Z|`. -/
theorem extracted_deadEnd_depth {u t : Word (Fin n)}
    (hole : (extractedInstance c φ ψ p q).IsHole u t)
    (deadEnd : ∀ a, (extractedInstance c φ ψ p q).A.step ((extractedInstance c φ ψ p q).A.run u) a ∈
      (extractedInstance c φ ψ p q).bad) (x : Word (Fin n)) :
    (Holes.restLengths (Marked.pair u t) univ x).card ≤
      depthBound (Fintype.card X) (Fintype.card Z) := by
  let I := extractedInstance c φ ψ p q
  have bad (S : Finset (X × Bool)) : S ∈ I.bad ↔ (S ∩ factReachableVariables c φ).Nonempty := by
    simp [I, extractedInstance]
  have safe w (hw : w <+: u) : ¬ (I.A.run w ∩ factReachableVariables c φ).Nonempty := fun h =>
    I.safeFrom_end (I.safeFrom_prefix hole.safe hw) ((bad _).mpr h)
  have out (a : Fin n) : (I.A.run (u ++ [a]) ∩ factReachableVariables c φ).Nonempty := by
    apply (bad _).mp
    simpa [LDFA.run_snoc] using deadEnd a
  obtain ⟨s, _, e, _, align, hhead⟩ := hole.hasHead
  have live : (I.B'.run (t.take e)).Nonempty :=
    ((Finset.mem_filter.mp hhead).2 : (I.A'.atCut u s ∩ I.B'.atCut t e).Nonempty).mono
      Finset.inter_subset_right
  have shared : t.drop e <:+ u := align.drop_eq ▸ List.drop_suffix ..
  have stop (a : Fin n) : I.B'.run (t ++ [a]) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro nonempty
    have hd := ((extractedInstance_firstRej_isSome p q t).mp hole.hasRej).2
    have h := head_prefix_rootDead (c := c) (ψ := ψ) (p := p) (γ := t ++ [a])
      (i := t.length) nonempty (by simp)
    exact hd (by simpa using h)
  have depth := pair_depth_le (qstep_atomic (signedSys c φ)) (pstep_atomic (signedSys c ψ))
    I.A.start (factReachableVariables c φ) I.B'.start u t x safe out align.right_le shared live stop
  simpa only [depthBound, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Nat.mul_comm 2] using depth

/-- Every mortal extracted hole extends by a common suffix to a dead-end hole of depth at most
`depthBound |X| |Z|`. -/
theorem exists_linear_depth_hole {u t : Word (Fin n)}
    (h : (extractedInstance c φ ψ p q).IsHole u t)
    (hm : (extractedInstance c φ ψ p q).Mortal ((extractedInstance c φ ψ p q).A.run u)) :
    ∃ θ, (extractedInstance c φ ψ p q).IsHole (u ++ θ) (t ++ θ) ∧
      (∀ a, (extractedInstance c φ ψ p q).A.step
          ((extractedInstance c φ ψ p q).A.run (u ++ θ)) a ∈
        (extractedInstance c φ ψ p q).bad) ∧
      ∀ x, (Holes.restLengths (Marked.pair (u ++ θ) (t ++ θ)) univ x).card ≤
        depthBound (Fintype.card X) (Fintype.card Z) := by
  obtain ⟨θ, hh, deadEnd⟩ := exists_deadEnd_hole _ h hm
  exact ⟨θ, hh, deadEnd, extracted_deadEnd_depth p q hh deadEnd⟩

end DeciENSSE.Core.Mixed.HoleBound
