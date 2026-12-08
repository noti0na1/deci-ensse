import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import DeciENSSE.Core.Mixed.Unit.UnitAction
import DeciENSSE.Tuple.Holes.StoppedDepth

/-! # Stopped depth of the structural unit reader

Because `unitStructuralReader` has a single coordinate, a stopped coordinate of a hole `w` has
every one-letter extension entering the dead sink: `w` is root-dead in `ψ`, while no `w ++ [a]`
is root-dead. Consequently, the consequent upper summary of `w` meets `forbiddenPredecessors c ψ`
at the end of `w` itself (`exists_mem_forbiddenPredecessors_of_maximal`).

For any test word `x`, charging each positive length `d` such that `x.take d <:+ w` to a signed
consequent variable reached before `x.take d` that transitions along `x.take d` to a forbidden
predecessor is injective (`card_suffix_lengths_le`): two distinct lengths `d₁ < d₂` charged to the
same variable would make a one-letter extension of `w` root-dead. Thus the stopped depth is at
most `2 * (|X| + |Z|)` (`unit_stopped_depth`).

## Main declarations

- `exists_mem_forbiddenPredecessors_of_maximal`: maximal root-dead words hit
  `forbiddenPredecessors` at their endpoint.
- `card_le_of_charge`: bounding a finite index set via an injective charge into a finite type.
- `card_suffix_lengths_le`, `unit_stopped_depth`: linear stopped-depth bound `2 * (|X| + |Z|)`.
-/

namespace DeciENSSE.Core.Mixed

open Core Core.Full Core.Words Tuple.Readers Tuple.Holes

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}

/-- A maximal root-dead word `w` (root-dead, with no root-dead one-letter extension) already
meets `forbiddenPredecessors c ψ` at its endpoint. -/
theorem exists_mem_forbiddenPredecessors_of_maximal {p : X × Bool} {w : List (Fin n)}
    (hd : RootDead c ψ p w)
    (hmax : ∀ a, ¬ RootDead c ψ p (w ++ [a])) :
    ∃ r ∈ Automata.P (signedSys c ψ) (.inl p.1, p.2) w, r ∈ forbiddenPredecessors c ψ := by
  obtain ⟨z, r, hr⟩ := hd
  cases z with
  | nil =>
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hr
    exact ⟨r, by simpa using h1, h2⟩
  | cons a z =>
    exact absurd ⟨z, r, by simpa [List.append_assoc] using hr⟩ (hmax a)

/-- Charging bound: if every index in `F` is charged to some element of `V` and no two distinct
indices share a charge target, then `F.card ≤ |V|`. -/
theorem card_le_of_charge {V : Type*} [Fintype V] (F : Finset ℕ) (charge : ℕ → V → Prop)
    (cover : ∀ k ∈ F, ∃ v, charge k v)
    (sep : ∀ m ∈ F, ∀ n ∈ F, m < n → ∀ v, charge m v → charge n v → False) :
    F.card ≤ Fintype.card V := by
  classical
  refine (Finset.card_le_card_of_forall_subsingleton charge (t := Finset.univ)
    (fun k hk => (cover k hk).imp fun v hv => ⟨Finset.mem_univ v, hv⟩) ?_).trans_eq
    Finset.card_univ
  rintro v - m ⟨hm, hmv⟩ n ⟨hn, hnv⟩
  rcases lt_trichotomy m n with h | h | h
  · exact (sep m hm n hn h v hmv hnv).elim
  · exact h
  · exact (sep n hn m hm h v hnv hmv).elim

/-- For any maximal root-dead word `w` and any test word `x`, at most `2 * (|X| + |Z|)` positive
lengths `d` satisfy `x.take d <:+ w`. -/
theorem card_suffix_lengths_le {p : X × Bool} {w : List (Fin n)} (hd : RootDead c ψ p w)
    (hmax : ∀ a, ¬ RootDead c ψ p (w ++ [a])) (x : List (Fin n)) :
    ((Finset.range (x.length + 1)).filter fun d => 0 < d ∧ x.take d <:+ w).card ≤
      2 * (Fintype.card X + Fintype.card Z) := by
  obtain ⟨r, hr, hforb⟩ := exists_mem_forbiddenPredecessors_of_maximal hd hmax
  -- Charge `d` to a signed variable reached before `x.take d` that leads to `r` along `x.take d`.
  let charge (d : ℕ) (y : (X ⊕ Z) × Bool) : Prop :=
    ∃ pre, pre ++ x.take d = w ∧ y ∈ Automata.P (signedSys c ψ) (.inl p.1, p.2) pre ∧
      r ∈ upperRun c ψ {y} (x.take d)
  refine (card_le_of_charge _ charge ?_ ?_).trans_eq (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    ring)
  · intro d hd'
    obtain ⟨-, -, pre, hpre⟩ := Finset.mem_filter.mp hd'
    have hr' := hr
    rw [← hpre, ← upperRun_P] at hr'
    obtain ⟨y, hy, hry⟩ := mem_upperRun_iff.mp hr'
    exact ⟨y, pre, hpre, hy, hry⟩
  -- Two lengths charged to the same variable produce a root-dead one-letter extension of `w`.
  rintro d₁ - d₂ hd₂ hlt y ⟨pre₁, hp₁, hy₁, -⟩ ⟨-, -, -, hr₂⟩
  have hle : d₂ ≤ x.length := by
    have hmem := Finset.mem_range.mp (Finset.mem_filter.mp hd₂).1
    omega
  have hx : x.take d₂ = x.take d₁ ++ (x.take d₂).drop d₁ := by
    have h := List.take_append_drop d₁ (x.take d₂)
    rw [List.take_take, Nat.min_eq_left hlt.le] at h
    exact h.symm
  have hrem : (x.take d₂).drop d₁ ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_drop, List.length_take, List.length_nil] at hl
    omega
  obtain ⟨a, rem, hrem'⟩ := List.exists_cons_of_ne_nil hrem
  have hmem : r ∈ Automata.P (signedSys c ψ) (.inl p.1, p.2) (pre₁ ++ x.take d₂) := by
    rw [← upperRun_P]
    exact mem_upperRun_iff.mpr ⟨y, hy₁, hr₂⟩
  rw [hx, ← List.append_assoc, hp₁, hrem'] at hmem
  exact hmax a ⟨rem, r, Finset.mem_inter.mpr
    ⟨by simpa [List.append_assoc] using hmem, hforb⟩⟩

/-- Stopped depth of `unitStructuralReader` is at most `2 * (|X| + |Z|)`. -/
theorem unit_stopped_depth (p : X × Bool) {W : Fin 1 → List (Fin n)} {F : Finset (Fin 1)}
    (hW : (unitStructuralReader c φ ψ p).IsHole W)
    (hF : Stopped (unitStructuralReader c φ ψ p) W F) (x : List (Fin n)) :
    (restLengths W F x).card ≤ 2 * (Fintype.card X + Fintype.card Z) := by
  cases hF with
  | empty => simp [restLengths]
  | @insert F₀ i _ fresh stops =>
    have hF₀ : F₀ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj => fresh (Subsingleton.elim i j ▸ hj)
    subst hF₀
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have dies (a : Fin n) : (unitStructuralReader c φ ψ p).step
        ((unitStructuralReader c φ ψ p).endState W 0) a = (unitStructuralReader c φ ψ p).dead :=
      (stops a).resolve_right (by simp)
    have hd : RootDead c ψ p (W 0) := by
      by_contra h
      apply (hW.1 0).1 (W 0).length le_rfl
      simp only [Table.runPrefix, List.take_length]
      exact unitStructuralReader_run_of_not_rootDead (φ := φ) h
    have hmax (a : Fin n) : ¬ RootDead c ψ p (W 0 ++ [a]) := by
      intro h
      have h1 := unitStructuralReader_run_of_rootDead (φ := φ) h
      rw [Tuple.runFrom_snoc] at h1
      have h2 := dies a
      simp only [Table.endState, Table.runPrefix, List.take_length] at h2
      rw [h2] at h1
      exact Option.some_ne_none _ h1.symm
    have hrest : restLengths W (insert 0 ∅) x =
        (Finset.range (x.length + 1)).filter fun d => 0 < d ∧ x.take d <:+ W 0 := by
      ext d
      simp [restLengths]
    rw [hrest]
    exact card_suffix_lengths_le hd hmax x

end DeciENSSE.Core.Mixed
