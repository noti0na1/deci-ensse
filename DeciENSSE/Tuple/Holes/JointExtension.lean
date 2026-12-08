import DeciENSSE.Tuple.Readers.Basic

/-! # One-letter extensions of a hole

A *comparison* between a *host* word `x` and a *target* word `y` is a pair of cuts at which the
suffix of the target is a prefix of the suffix of the host. A tuple is a hole when every
coordinate is eligible and no comparison between any pair of its words (possibly equal) yields an
admitted state pair (`SafeAgainst`, `isHole_iff_safeAgainst`).

Consider appending one letter to a subset of coordinates of a hole while keeping the remaining
coordinates fixed (`extend`). Any comparison whose target was extended either places its target cut
at the new endpoint, where the target state is a live successor of a rejected state and is never
admitted, or shortens to a comparison of the original hole. A comparison whose target remained
fixed and whose host was extended is new only when the target suffix aligns with the new end of
the host; if its state pair is admitted, the appended letter is *blocked* by that target
(`Blocked`). Consequently, the extension is a hole if and only if every appended letter keeps its
run alive and is not blocked by any unextended coordinate (`joint_extension_iff`).

## Main declarations

- `SafeAgainst`, `safeAgainst_iff_cuts`, `SafeAgainst.prefix_host`, `isHole_iff_safeAgainst`:
  absence of admitted comparisons between a host and a target.
- `extend`, `Blocked`: one-letter extensions and blocked letters.
- `joint_extension_iff`: characterization of one-letter extensions of a hole that remain holes.
-/

namespace DeciENSSE.Tuple.Holes

open Automata Readers Readers.Table

variable {α S : Type} {k : ℕ} (M : StructuralReader α S k)

/-- The host word `x` read from `p` is safe against the target word `y` read from `q` when no
comparison yields an admitted state pair. That is, whenever `x = u ++ r` and `y = v ++ s` with
`s <+: r`, the states reached after `u` and `v` are not admitted. -/
def SafeAgainst (p : S) (x : List α) (q : S) (y : List α) : Prop :=
  ∀ u r v s, x = u ++ r → y = v ++ s → s <+: r →
    M.admitted (runFrom M.step p u) (runFrom M.step q v) = false

variable {M}

/-- Safety formulated in terms of cuts: no host cut `a` and target cut `b` with `y.drop b <+:
x.drop a` yield an admitted state pair. -/
theorem safeAgainst_iff_cuts {p q : S} {x y : List α} :
    SafeAgainst M p x q y ↔ ∀ a ≤ x.length, ∀ b ≤ y.length, y.drop b <+: x.drop a →
      M.admitted (runFrom M.step p (x.take a)) (runFrom M.step q (y.take b)) = false := by
  constructor
  · intro h a _ b _ hp
    exact h _ _ _ _ (List.take_append_drop ..).symm (List.take_append_drop ..).symm hp
  · rintro h u r v s rfl rfl hp
    simpa using h u.length (by simp) v.length (by simp) (by simpa using hp)

/-- Every prefix of a safe host remains safe against the same target. -/
theorem SafeAgainst.prefix_host {p q : S} {x y u : List α} (h : SafeAgainst M p x q y)
    (hp : u <+: x) : SafeAgainst M p u q y := by
  obtain ⟨z, rfl⟩ := hp
  intro v r a s hv ha pref
  exact h v (r ++ z) a s (by simp [hv, List.append_assoc]) ha (pref.trans (List.prefix_append ..))

/-- A tuple is a hole if and only if every coordinate is eligible and every word is safe against
every word (including itself). -/
theorem isHole_iff_safeAgainst [DecidableEq α] [DecidableEq S] {W : Fin k → List α} :
    M.IsHole W ↔ (∀ i, M.Eligible W i) ∧
      ∀ i j, SafeAgainst M (M.start i) (W i) (M.start j) (W j) := by
  refine and_congr_right fun _ => forall₂_congr fun i j => ?_
  rw [safeAgainst_iff_cuts]
  constructor
  · intro h a ha b hb hp
    exact h _ (pair_mem_channel ha hb hp)
  · intro h pq hpq
    obtain ⟨a, ha, b, hb, hp, rfl⟩ := mem_channel.mp hpq
    exact h a ha b hb hp

/-- Append `a` to coordinate `i` when `e i = some a`, and keep `W i` unchanged when `e i = none`. -/
def extend (W : Fin k → List α) (e : Fin k → Option α) (i : Fin k) : List α :=
  W i ++ (e i).toList

/-- The letter `a` appended to the host `W i` is *blocked* by the target `W j` when `W i ++ [a]`
and `W j` share a suffix `s` (possibly empty) preceded by an admitted state pair. This represents
a new admitted comparison whose target suffix aligns with the new endpoint of the host. -/
def Blocked (M : StructuralReader α S k) (W : Fin k → List α) (i : Fin k) (a : α)
    (j : Fin k) : Prop :=
  ∃ u v s, W i ++ [a] = u ++ s ∧ W j = v ++ s ∧
    M.admitted (runFrom M.step (M.start i) u) (runFrom M.step (M.start j) v) = true

private theorem split_snoc {w u r : List α} {a : α} (h : w ++ [a] = u ++ r) :
    (u = w ++ [a] ∧ r = []) ∨ ∃ t, w = u ++ t ∧ r = t ++ [a] := by
  cases r using List.reverseRecOn with
  | nil => exact Or.inl ⟨by simpa using h.symm, rfl⟩
  | append_singleton t b =>
    rw [← List.append_assoc] at h
    obtain ⟨hw, hb⟩ := List.append_inj' h rfl
    cases List.singleton_injective hb
    exact Or.inr ⟨t, hw, rfl⟩

/-- Appending a letter to a safe host preserves safety against an unextended target if and only if
that target does not block the letter. -/
private theorem safe_snoc_host {W : Fin k → List α} {i j : Fin k} {a : α}
    (hold : SafeAgainst M (M.start i) (W i) (M.start j) (W j)) :
    SafeAgainst M (M.start i) (W i ++ [a]) (M.start j) (W j) ↔ ¬ Blocked M W i a j := by
  constructor
  · rintro h ⟨u, v, s, hu, hv, hadm⟩
    exact Bool.false_ne_true ((h u s v s hu hv (List.prefix_refl _)).symm.trans hadm)
  · intro h u r v s hu hv hp
    by_cases he : s = r
    · subst s
      exact Bool.eq_false_iff.mpr fun hadm => h ⟨u, v, r, hu, hv, hadm⟩
    have hlt : s.length < r.length :=
      lt_of_le_of_ne hp.length_le fun hlen => he (hp.eq_of_length hlen)
    rcases split_snoc hu with ⟨_, rfl⟩ | ⟨t, ht, rfl⟩
    · simp at hlt
    · exact hold u t v s ht hv
        (List.prefix_of_prefix_length_le hp (List.prefix_append t [a])
          (Nat.le_of_lt_succ (by simpa using hlt)))

/-- Appending a live letter to a target that ends in a rejected state preserves safety even when
the host also grows by at most one letter. A comparison at the new end of the target has a live
successor of a rejected state as its target state, and every other comparison shortens to one on
the original words. -/
private theorem safe_snoc_target {p q : S} {x y : List α} {b : α} (e : Option α)
    (h : SafeAgainst M p x q y) (hr : M.rejected (runFrom M.step q y) = true)
    (hl : M.step (runFrom M.step q y) b ≠ M.dead) :
    SafeAgainst M p (x ++ e.toList) q (y ++ [b]) := by
  intro u r v s hx hy hp
  rcases split_snoc hy with ⟨rfl, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [runFrom_snoc]
    exact M.not_admitted_step_of_rejected _ _ _ hr hl
  have hp' : t <+: r := (List.prefix_append ..).trans hp
  cases e with
  | none => exact h u r v t (by simpa using hx) ht hp'
  | some a =>
    rcases split_snoc hx with ⟨_, rfl⟩ | ⟨z, hz, rfl⟩
    · have := hp.length_le
      simp at this
    · have hlen := hp.length_le
      exact h u z v t hz ht
        (List.prefix_of_prefix_length_le hp' (List.prefix_append z [a]) (by simpa using hlen))

private theorem endState_extend {W : Fin k → List α} {e : Fin k → Option α} {i : Fin k}
    {a : α} (he : e i = some a) :
    M.endState (extend W e) i = M.step (M.endState W i) a := by
  simp only [endState, runPrefix, List.take_length]
  simp [extend, he, runFrom_snoc]

private theorem eligible_extend_iff {W : Fin k → List α} {e : Fin k → Option α} {i : Fin k}
    (h : M.Eligible W i) :
    M.Eligible (extend W e) i ↔ ∀ a, e i = some a → M.step (M.endState W i) a ≠ M.dead := by
  constructor
  · intro h' a he
    rw [← endState_extend he]
    exact h'.1 _ le_rfl
  · intro hl
    cases he : e i with
    | none => exact (M.eligible_congr (by simp [extend, he] : extend W e i = W i)).2 h
    | some a =>
      refine ⟨fun b hb => ?_, ?_⟩
      · by_cases hle : b ≤ (W i).length
        · simpa [runPrefix, extend, he, List.take_append_of_le_length hle] using h.1 b hle
        · have hb' : b = (extend W e i).length := by simp [extend, he] at hb ⊢; omega
          subst b
          show M.endState (extend W e) i ≠ M.dead
          rw [endState_extend he]
          exact hl a he
      · rw [endState_extend he]
        exact M.rejected_step _ _ h.2 (hl a he)

/-- Extending a hole by one letter at the coordinates where `e` is defined produces a hole if and
only if every appended letter keeps its run alive and is not blocked by any unextended
coordinate. -/
theorem joint_extension_iff [DecidableEq α] [DecidableEq S] {W : Fin k → List α}
    (hW : M.IsHole W) (e : Fin k → Option α) :
    M.IsHole (extend W e) ↔ ∀ i a, e i = some a →
      M.step (M.endState W i) a ≠ M.dead ∧ ∀ j, e j = none → ¬ Blocked M W i a j := by
  obtain ⟨hel, hs⟩ := isHole_iff_safeAgainst.mp hW
  rw [isHole_iff_safeAgainst]
  constructor
  · rintro ⟨h, hsafe⟩ i a hi
    refine ⟨(eligible_extend_iff (hel i)).mp (h i) a hi, fun j hj => ?_⟩
    exact (safe_snoc_host (hs i j)).mp (by simpa [extend, hi, hj] using hsafe i j)
  · intro h
    refine ⟨fun i => (eligible_extend_iff (hel i)).2 fun a ha => (h i a ha).1, fun i j => ?_⟩
    cases hj : e j with
    | some b =>
      have hb := (h j b hj).1
      simpa [extend, hj] using safe_snoc_target (e i) (hs i j)
        (by simpa [endState, runPrefix] using (hel j).2)
        (by simpa [endState, runPrefix] using hb)
    | none =>
      cases hi : e i with
      | none => simpa [extend, hi, hj] using hs i j
      | some a => simpa [extend, hi, hj] using
          (safe_snoc_host (hs i j)).2 ((h i a hi).2 j hj)

end DeciENSSE.Tuple.Holes
