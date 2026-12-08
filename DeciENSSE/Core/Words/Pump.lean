import DeciENSSE.Core.Words.Deletion

/-! # The pump for periodic pre-holes

Let `ξ` be purely periodic with least period `p`. Four targeted factor deletions each preserve
`PumpInvariant` and the spine endpoint while strictly shortening the total word length:

1. `shrink_spineEnd`: delete an absorbed periodic factor from the spine's periodic tail.
2. `shrink_partnered`: delete matched factors from the partnered aperiodic-prefix cuts of both
   words simultaneously.
3. `shrink_spinePrefix`: delete a factor between two unpartnered spine aperiodic-prefix cuts.
4. `shrink_targetPrefix`: delete a factor between two unpartnered target aperiodic-prefix cuts.

When none of the four deletions applies, counting cuts bounds both word lengths strictly below
`pumpBound` (`count_short`), yielding `pump` by strong induction on total length.

## Main declarations

- `TwoWordInstance.Shrinks`: existence of a strictly shorter pair satisfying `PumpInvariant` with
  the same spine endpoint.
- `TwoWordInstance.shrink_spineEnd`, `TwoWordInstance.shrink_partnered`,
  `TwoWordInstance.shrink_spinePrefix`, `TwoWordInstance.shrink_targetPrefix`: the four deletions.
- `TwoWordInstance.partnered`, `TwoWordInstance.unpartnered`, `TwoWordInstance.count_short`,
  `TwoWordInstance.pump_step`: cut-counting argument.
- `TwoWordInstance.pump`: periodic pre-hole pumping theorem.
-/

namespace DeciENSSE.Core.Words.TwoWordInstance

variable {α : Type*}
variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-! ## Shrinking step and the four deletions -/

/-- Existence of a strictly shorter pair satisfying `PumpInvariant` with the same spine endpoint. -/
def Shrinks (ξ : ℕ → α) (u t : Word α) : Prop :=
  ∃ u' t', I.PumpInvariant ξ u' t' ∧ I.A.run u' = I.A.run u ∧
    u'.length + t'.length < u.length + t.length

/-- Wrapper around `pumpInvariant_delete` producing `Shrinks` from factorizations `u = x ++ w ++ y`
and `t = x' ++ w' ++ y'` where at least one deleted factor is nonempty. -/
theorem shrink_of_delete {ξ : ℕ → α} {u t x w y x' w' y' : Word α}
    (hu : x ++ w ++ y = u) (ht : x' ++ w' ++ y' = t) (hpos : w ≠ [] ∨ w' ≠ [])
    (hself : I.SelfAdmitFree ξ (x' ++ y'))
    (hg : I.PumpInvariant ξ u t)
    (hA : I.A.runFrom (I.A.run x) w = I.A.run x)
    (hA' : I.A'.runFrom (I.A'.run x) w = I.A'.run x)
    (hB : I.B.runFrom (I.B.run x') w' = I.B.run x')
    (hB' : I.B'.runFrom (I.B'.run x') w' = I.B'.run x')
    (hDD : ∀ s < x.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ x.length - s + w.length + y.length ∧
      prepend (x.drop s ++ w ++ y) ξ = prepend (x'.drop e ++ w' ++ y') ξ)
    (hDS : ∀ s < x.length, ∀ k ≤ y'.length,
      y'.length - k ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (y'.drop k) ξ →
      prepend (x.drop s ++ w ++ y) ξ = prepend (y'.drop k) ξ)
    (hSD : ∀ k ≤ y.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ y.length - k →
      prepend (y.drop k) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ y.length - k ∧
      prepend (y.drop k) ξ = prepend (x'.drop e ++ w' ++ y') ξ)
    (hhead : ∃ s e, I.HeadEvent u t s e ∧
      ((x.length + w.length ≤ s ∧ x'.length + w'.length ≤ e) ∨
        (s ≤ x.length ∧ e ≤ x'.length ∧ x.length - s = x'.length - e ∧
          w.length = w'.length))) :
    I.Shrinks ξ u t := by
  subst hu ht
  refine ⟨x ++ y, x' ++ y', I.pumpInvariant_delete hg hself hA hA' hB hB' hDD hDS hSD hhead,
    (I.A.run_delete y hA).symm, ?_⟩
  simp only [List.length_append]
  rcases hpos with h | h
  · have hlen := List.length_pos_iff.mpr h
    omega
  · have hlen := List.length_pos_iff.mpr h
    omega

variable {ξ : ℕ → α} {p : ℕ}

/-- **Deletion 1 (spine periodic tail).** When `u.length - ru ≥ (t.length - rt) + |SA| * |SA'| * p`,
delete an absorbed factor from the spine's periodic tail at end distance at least `t.length - rt`.
-/
theorem shrink_spineEnd (hp : LeastStreamPeriod ξ p) {u t : Word α} {ru rt : ℕ}
    (hg : I.PumpInvariant ξ u t) (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (h : t.length - rt + Fintype.card (SA × SA' × Fin p) ≤ u.length - ru) :
    I.Shrinks ξ u t := by
  have hul := hu.le_length
  have htl := ht.le_length
  have hc : 0 < Fintype.card (SA × SA' × Fin p) :=
    Fintype.card_pos_iff.mpr ⟨(I.A.start, I.A'.start, ⟨0, hp.1⟩)⟩
  obtain ⟨d₁, d₂, hlt, hle, hf⟩ := exists_lt_map_eq _
    (fun d => (I.A.atCut u (u.length - (t.length - rt + d)),
      I.A'.atCut u (u.length - (t.length - rt + d)),
      (⟨(t.length - rt + d) % p, Nat.mod_lt _ hp.1⟩ : Fin p))) le_rfl
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hf
  obtain ⟨hfA, hfA', hfm⟩ := hf
  obtain ⟨x, w, hu', hxl, hwl⟩ := exists_split3 u (i := u.length - (t.length - rt + d₂))
    (j := u.length - (t.length - rt + d₁)) (by omega) (by omega)
  have hW : prepend w (prepend (u.drop (u.length - (t.length - rt + d₁))) ξ) =
      prepend (u.drop (u.length - (t.length - rt + d₁))) ξ := by
    rw [← prepend_assoc, ← drop_mid_eq hu', hxl]
    exact hu.cut_eq hp (by omega) (by omega) (by omega) (by omega) (by
      rw [show u.length - (u.length - (t.length - rt + d₂)) = t.length - rt + d₂ by omega,
        show u.length - (u.length - (t.length - rt + d₁)) = t.length - rt + d₁ by omega]
      exact hfm.symm)
  refine I.shrink_of_delete (x' := []) (w' := []) (y' := t) hu' (by simp)
    (Or.inl (List.ne_nil_of_length_pos (by omega))) ?_ hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using hg.selfFree
  · exact I.A.runFrom_of_atCut hu' hxl (by omega) hfA.symm
  · exact I.A'.runFrom_of_atCut hu' hxl (by omega) hfA'.symm
  · rfl
  · rfl
  · intro s _ e he
    simp at he
  · intro s _ k _ _ hsuf
    rw [prepend_mid hW]
    exact hsuf
  · intro k _ e he
    simp at he
  · obtain ⟨s₀, -, e₀, -, hev₀⟩ := hg.hasHead
    have hm := aligned_le_min hp hu ht (by omega) hev₀.aligned
    have hs₀ := hev₀.aligned.left_le
    exact ⟨s₀, e₀, hev₀, Or.inl ⟨by omega, by simp⟩⟩

/-- **Deletion 2 (partnered aperiodic prefixes).** When more than `2 * |SA| * |SA'| * |SB| * |SB'|`
aperiodic-prefix cuts of `u` have suffix-matching partners in `t`, delete the equal factor between
two matching cuts simultaneously from `u` and `t`. -/
theorem shrink_partnered (hp : LeastStreamPeriod ξ p) {u t : Word α} {ru rt : ℕ}
    (hg : I.PumpInvariant ξ u t) (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (P : Finset ℕ)
    (hP : ∀ j ∈ P, j < ru ∧ ∃ e ≤ t.length, prepend (u.drop j) ξ = prepend (t.drop e) ξ)
    (h : Fintype.card (SA × SA' × SB × SB' × Bool) < P.card) : I.Shrinks ξ u t := by
  classical
  have hul := hu.le_length
  have htl := ht.le_length
  -- Locate each partnered spine cut's unique target partner `rt - (ru - j)`.
  have hpart : ∀ j ∈ P, j < ru ∧ ru - j ≤ rt ∧
      prepend (u.drop j) ξ = prepend (t.drop (rt - (ru - j))) ξ := by
    intro j hj
    obtain ⟨hjr, e, he, heq⟩ := hP j hj
    obtain ⟨her, hrl⟩ := partner_eq hu ht hjr he heq
    refine ⟨hjr, by omega, ?_⟩
    rwa [show rt - (ru - j) = e by omega]
  -- Pigeonhole on the four automaton states plus the `HeadFrom` flag.
  obtain ⟨j₁, hj₁, j₂, hj₂, hlt, hf⟩ := exists_lt_map_eq_finset P
    (fun j => (I.A.atCut u j, I.A'.atCut u j, I.B.atCut t (rt - (ru - j)),
      I.B'.atCut t (rt - (ru - j)), decide (I.HeadFrom u t j))) h
  simp only [Prod.mk.injEq, decide_eq_decide] at hf
  obtain ⟨hfA, hfA', hfB, hfB', hfh⟩ := hf
  obtain ⟨hr₁, hle₁, hU₁⟩ := hpart j₁ hj₁
  obtain ⟨hr₂, hle₂, hU₂⟩ := hpart j₂ hj₂
  -- Factor `u` and `t` at the matched pairs; equal infinite suffixes force `w = w'`.
  obtain ⟨x, w, hu', hxl, hwl⟩ := exists_split3 u hlt.le (by omega : j₂ ≤ u.length)
  obtain ⟨x', w', ht', hxl', hwl'⟩ := exists_split3 t (i := rt - (ru - j₁))
    (j := rt - (ru - j₂)) (by omega) (by omega)
  have hX := nonSelfSimilar_of_prefix hp hu hr₂
  have hww : w = w' := by
    have h1 : prepend (w ++ u.drop j₂) ξ = prepend (w' ++ t.drop (rt - (ru - j₂))) ξ := by
      rw [← drop_mid_eq hu', ← drop_mid_eq ht', hxl, hxl']
      exact hU₁
    rw [prepend_assoc, prepend_assoc, ← hU₂] at h1
    exact ((prepend_eq_iff_of_length_eq (by omega) _ _).mp h1).1
  -- Apply `shrink_of_delete`; non-self-similarity discharges the shallow/deep cross cases.
  refine I.shrink_of_delete hu' ht' (Or.inl (List.ne_nil_of_length_pos (by omega))) ?_ hg ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · apply I.selfAdmitFree_delete_prefix (ht' ▸ hg.selfFree)
    · exact I.B.runFrom_of_atCut ht' hxl' (by omega) hfB
    · rw [← hU₂]
      exact hX
  · exact I.A.runFrom_of_atCut hu' hxl (by omega) hfA
  · exact I.A'.runFrom_of_atCut hu' hxl (by omega) hfA'
  · exact I.B.runFrom_of_atCut ht' hxl' (by omega) hfB
  · exact I.B'.runFrom_of_atCut ht' hxl' (by omega) hfB'
  · intro s hs e he _ hsuf
    rw [prepend_assoc, prepend_assoc, ← hU₂] at hsuf
    have h2 := hX.prepend_inj hsuf
    have h3 := congrArg List.length h2
    simp only [List.length_drop] at h3
    refine ⟨by omega, ?_⟩
    rw [prepend_assoc (x.drop s ++ w), prepend_assoc (x'.drop e ++ w'), ← hU₂, h2, hww]
  · intro s hs k hk _ hsuf
    exfalso
    rw [prepend_assoc, ← prepend_shift _ ξ hk, ← hU₂] at hsuf
    exact hX.ne_shift (List.ne_nil_of_length_pos (by simp; omega)) k hsuf
  · intro k hk e he _ hsuf
    exfalso
    rw [prepend_assoc, ← prepend_shift _ ξ hk, ← hU₂] at hsuf
    exact hX.ne_shift (List.ne_nil_of_length_pos (by simp; omega)) k hsuf.symm
  · -- Preserve a head event past `(j₂, rt - (ru - j₂))` or strictly before `(j₁, rt - (ru - j₁))`.
    obtain ⟨s₀, -, e₀, -, hev₀⟩ := hg.hasHead
    by_cases hH : I.HeadFrom u t j₂
    · obtain ⟨s, e, hs, hev⟩ := hH
      have hsl := hev.aligned.left_le
      have hel := hev.aligned.right_le
      refine ⟨s, e, hev, Or.inl ⟨by omega, ?_⟩⟩
      by_contra hc
      have hee : e ≤ rt - (ru - j₂) := by omega
      have h1 : prepend (u.drop s) ξ = prepend (t.drop e) ξ := by rw [hev.aligned.drop_eq]
      have h2 : (fun i => prepend (u.drop j₂) ξ ((s - j₂) + i)) = prepend (u.drop s) ξ := by
        rw [prepend_shift _ ξ (by simp; omega), List.drop_drop, Nat.add_sub_cancel' hs]
      rw [← h2, drop_split t hee, prepend_assoc, ← hU₂] at h1
      exact hX.ne_shift (List.ne_nil_of_length_pos (by simp; omega)) _ h1.symm
    · have hs₀ : s₀ < j₁ := by
        by_contra hc
        exact hH (hfh.mp ⟨s₀, e₀, by omega, hev₀⟩)
      obtain ⟨hle, hdr⟩ := aligned_shift hev₀.aligned hs₀.le (by omega)
      have hX₁ : NonSelfSimilar (prepend (t.drop (rt - (ru - j₁))) ξ) := by
        rw [← hU₁]
        exact nonSelfSimilar_of_prefix hp hu hr₁
      have he := cut_unique hX₁ hle (by omega) (by rw [← hdr]; exact hU₁)
      have hd := aligned_depth hev₀.aligned
      exact ⟨s₀, e₀, hev₀, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩

/-- **Deletion 3 (unpartnered spine prefix).** When more than `|SA| * |SA'|` aperiodic-prefix cuts
of `u` are unpartnered, delete the factor between two with matching `(A, A')` states. -/
theorem shrink_spinePrefix (hp : LeastStreamPeriod ξ p) {u t : Word α} {ru : ℕ}
    (hg : I.PumpInvariant ξ u t) (hu : PeriodicSplit ξ p u ru) (P : Finset ℕ)
    (hP : ∀ j ∈ P, j < ru ∧ ∀ e ≤ t.length, prepend (u.drop j) ξ ≠ prepend (t.drop e) ξ)
    (h : Fintype.card (SA × SA') < P.card) : I.Shrinks ξ u t := by
  have hul := hu.le_length
  obtain ⟨i, _, j, hj, hlt, hf⟩ := exists_lt_map_eq_finset P
    (fun j => (I.A.atCut u j, I.A'.atCut u j)) h
  simp only [Prod.mk.injEq] at hf
  obtain ⟨hjr, hun⟩ := hP j hj
  obtain ⟨x, w, hu', hxl, hwl⟩ := exists_split3 u hlt.le (by omega : j ≤ u.length)
  refine I.shrink_of_delete (x' := []) (w' := []) (y' := t) hu' (by simp)
    (Or.inl (List.ne_nil_of_length_pos (by omega))) ?_ hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using hg.selfFree
  · exact I.A.runFrom_of_atCut hu' hxl (by omega) hf.1
  · exact I.A'.runFrom_of_atCut hu' hxl (by omega) hf.2
  · rfl
  · rfl
  · intro s _ e he
    simp at he
  · intro s _ k hk _ hsuf
    exfalso
    rw [prepend_assoc] at hsuf
    exact unpartnered_ext hp hu hjr hun k hk hsuf
  · intro k _ e he
    simp at he
  · obtain ⟨s₀, -, e₀, -, hev₀⟩ := hg.hasHead
    have hs₀ : j ≤ s₀ := by
      by_contra hc
      obtain ⟨hle, hdr⟩ := aligned_shift hev₀.aligned (by omega : s₀ ≤ j) (by omega)
      exact hun _ hle (by rw [hdr])
    exact ⟨s₀, e₀, hev₀, Or.inl ⟨by omega, by simp⟩⟩

/-- **Deletion 4 (unpartnered target prefix).** When more than `|SB| * |SB'|` aperiodic-prefix cuts
of `t` are unpartnered, delete the factor between two with matching `(B, B')` states. -/
theorem shrink_targetPrefix (hp : LeastStreamPeriod ξ p) {u t : Word α} {rt : ℕ}
    (hg : I.PumpInvariant ξ u t) (ht : PeriodicSplit ξ p t rt) (P : Finset ℕ)
    (hP : ∀ e ∈ P, e < rt ∧ ∀ s ≤ u.length, prepend (t.drop e) ξ ≠ prepend (u.drop s) ξ)
    (h : Fintype.card (SB × SB') < P.card) : I.Shrinks ξ u t := by
  have htl := ht.le_length
  obtain ⟨i, _, j, hj, hlt, hf⟩ := exists_lt_map_eq_finset P
    (fun e => (I.B.atCut t e, I.B'.atCut t e)) h
  simp only [Prod.mk.injEq] at hf
  obtain ⟨hjr, hun⟩ := hP j hj
  obtain ⟨x', w', ht', hxl', hwl'⟩ := exists_split3 t hlt.le (by omega : j ≤ t.length)
  refine I.shrink_of_delete (x := []) (w := []) (y := u) (by simp) ht'
    (Or.inr (List.ne_nil_of_length_pos (by omega))) ?_ hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply I.selfAdmitFree_delete_prefix (ht' ▸ hg.selfFree)
    · exact I.B.runFrom_of_atCut ht' hxl' (by omega) hf.1
    · exact nonSelfSimilar_of_prefix hp ht hjr
  · rfl
  · rfl
  · exact I.B.runFrom_of_atCut ht' hxl' (by omega) hf.1
  · exact I.B'.runFrom_of_atCut ht' hxl' (by omega) hf.2
  · intro s hs
    simp at hs
  · intro s hs
    simp at hs
  · intro k hk e _ _ hsuf
    exfalso
    rw [prepend_assoc] at hsuf
    exact unpartnered_ext hp ht hjr hun k hk hsuf.symm
  · obtain ⟨s₀, -, e₀, -, hev₀⟩ := hg.hasHead
    have he₀ : j ≤ e₀ := by
      by_contra hc
      obtain ⟨hle, hdr⟩ := aligned_shift (aligned_symm hev₀.aligned) (by omega : e₀ ≤ j) (by omega)
      exact hun _ hle (by rw [hdr])
    exact ⟨s₀, e₀, hev₀, Or.inl ⟨by simp, by omega⟩⟩

/-! ## Counting cuts and iterative pumping -/

/-- Aperiodic-prefix cuts of `u` (before `r`) whose infinite suffix matches some cut of `t`. -/
noncomputable def partnered (ξ : ℕ → α) (u t : Word α) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter
    (fun j => ∃ e ≤ t.length, prepend (u.drop j) ξ = prepend (t.drop e) ξ)

/-- Aperiodic-prefix cuts of `u` (before `r`) whose infinite suffix matches no cut of `t`. -/
noncomputable def unpartnered (ξ : ℕ → α) (u t : Word α) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter
    (fun j => ¬ ∃ e ≤ t.length, prepend (u.drop j) ξ = prepend (t.drop e) ξ)

/-- If none of the four deletions applies, both words are strictly shorter than `pumpBound`: the
aperiodic prefixes are bounded by the partnered/unpartnered counts, `t.length - rt < |SB| * p` by
`periodicEnd_lt`, and `u.length - ru < (t.length - rt) + |SA| * |SA'| * p`. -/
theorem count_short {ξ : ℕ → α} {p : ℕ} (hp : LeastStreamPeriod ξ p)
    {u t : Word α} {ru rt : ℕ} (hg : I.PumpInvariant ξ u t)
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (h1 : u.length - ru < t.length - rt + Fintype.card (SA × SA' × Fin p))
    (h2 : (partnered ξ u t ru).card ≤ Fintype.card (SA × SA' × SB × SB' × Bool))
    (h3 : (unpartnered ξ u t ru).card ≤ Fintype.card (SA × SA'))
    (h4 : (unpartnered ξ t u rt).card ≤ Fintype.card (SB × SB')) :
    u.length <
        pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB') p ∧
      t.length <
        pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB') p := by
  classical
  have hul := hu.le_length
  have htl := ht.le_length
  have hend := I.periodicEnd_lt hp ht hg.properOpen hg.endRej
  have hru : (partnered ξ u t ru).card + (unpartnered ξ u t ru).card = ru := by
    simp only [partnered, unpartnered, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hrt : (partnered ξ t u rt).card + (unpartnered ξ t u rt).card = rt := by
    simp only [partnered, unpartnered, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hPtu : (partnered ξ t u rt).card ≤ (partnered ξ u t ru).card := by
    apply Finset.card_le_card_of_injOn (fun e => ru - (rt - e))
    · intro e he
      simp only [Finset.mem_coe, partnered, Finset.mem_filter, Finset.mem_range] at he
      obtain ⟨her, s, hs, heq⟩ := he
      obtain ⟨hsr, hrl⟩ := partner_eq_target hu ht her hs heq
      simp only [Finset.mem_coe, partnered, Finset.mem_filter, Finset.mem_range]
      rw [show ru - (rt - e) = s by omega]
      exact ⟨hsr, e, by omega, heq.symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, partnered, Finset.mem_filter, Finset.mem_range] at he₁ he₂
      obtain ⟨her₁, s₁, hs₁, heq₁⟩ := he₁
      obtain ⟨her₂, s₂, hs₂, heq₂⟩ := he₂
      have hp₁ := partner_eq_target hu ht her₁ hs₁ heq₁
      have hp₂ := partner_eq_target hu ht her₂ hs₂ heq₂
      simp only at heq
      omega
  rw [pumpBound_card]
  omega

/-- Any pair satisfying `PumpInvariant` with a word of length at least `pumpBound` admits one of
the four deletions. -/
theorem pump_step (hp : LeastStreamPeriod ξ p) {u t : Word α} (hg : I.PumpInvariant ξ u t)
    (hlong : pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA')
        (Fintype.card SB') p ≤ max u.length t.length) :
    I.Shrinks ξ u t := by
  obtain ⟨ru, hu⟩ := periodicSplit_exists hp.2.1 u
  obtain ⟨rt, ht⟩ := periodicSplit_exists hp.2.1 t
  by_cases h1 : t.length - rt + Fintype.card (SA × SA' × Fin p) ≤ u.length - ru
  · exact I.shrink_spineEnd hp hg hu ht h1
  by_cases h2 : Fintype.card (SA × SA' × SB × SB' × Bool) < (partnered ξ u t ru).card
  · refine I.shrink_partnered hp hg hu ht _ (fun j hj => ?_) h2
    simpa only [partnered, Finset.mem_filter, Finset.mem_range] using hj
  by_cases h3 : Fintype.card (SA × SA') < (unpartnered ξ u t ru).card
  · refine I.shrink_spinePrefix hp hg hu _ (fun j hj => ?_) h3
    simp only [unpartnered, Finset.mem_filter, Finset.mem_range, not_exists, not_and] at hj
    exact ⟨hj.1, fun e he heq => hj.2 e he heq⟩
  by_cases h4 : Fintype.card (SB × SB') < (unpartnered ξ t u rt).card
  · refine I.shrink_targetPrefix hp hg ht _ (fun e he => ?_) h4
    simp only [unpartnered, Finset.mem_filter, Finset.mem_range, not_exists, not_and] at he
    exact ⟨he.1, fun s hs heq => he.2 s hs heq⟩
  have hshort := I.count_short hp hg hu ht (not_le.mp h1) (not_lt.mp h2) (not_lt.mp h3)
    (not_lt.mp h4)
  omega

/-- Iterative deletion by strong induction on `u.length + t.length`. -/
theorem exists_short_pumpInvariant (hp : LeastStreamPeriod ξ p) {u t : Word α}
    (hg : I.PumpInvariant ξ u t) :
    ∃ u' t', I.PumpInvariant ξ u' t' ∧ I.A.run u' = I.A.run u ∧
      u'.length < pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA')
        (Fintype.card SB') p ∧
      t'.length < pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA')
        (Fintype.card SB') p := by
  induction hN : u.length + t.length using Nat.strong_induction_on generalizing u t with
  | ind N ih =>
    let B := pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB') p
    by_cases hs : u.length < B ∧ t.length < B
    · exact ⟨u, t, hg, rfl, hs⟩
    · rw [not_and_or] at hs
      obtain ⟨u', t', hg', hrun, hlt⟩ := I.pump_step hp hg (by omega)
      obtain ⟨u'', t'', hg'', hrun', hl⟩ := ih _ (hN ▸ hlt) hg' rfl
      exact ⟨u'', t'', hg'', hrun'.trans hrun, hl⟩

/-- **Periodic pre-hole pump.** If `ξ` is purely periodic with least period `p` and `(u, t)` is a
pre-hole for which `ξ` is survivor-free (both for events and for self-events), then there exists
such a pre-hole `(u', t')` with the same spine endpoint and both words strictly shorter than
`pumpBound = 2abcd + acp + bp + ac + bd`. -/
theorem pump (hp : LeastStreamPeriod ξ p) {u t : Word α}
    (hph : I.IsPreHole u t) (hsf : I.SurvivorFree u t ξ) (hself : I.SelfSurvivorFree t ξ) :
    ∃ u' t', I.IsPreHole u' t' ∧ I.SurvivorFree u' t' ξ ∧ I.SelfSurvivorFree t' ξ ∧
      I.A.run u' = I.A.run u ∧
      u'.length < pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA')
        (Fintype.card SB') p ∧
      t'.length < pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA')
        (Fintype.card SB') p := by
  obtain ⟨u', t', hg, hrun, hu', ht'⟩ :=
    I.exists_short_pumpInvariant hp ((I.pumpInvariant_iff ξ u t).mpr ⟨hph, hsf, hself⟩)
  obtain ⟨hph', hsf', hself'⟩ := (I.pumpInvariant_iff ξ u' t').mp hg
  exact ⟨u', t', hph', hsf', hself', hrun, hu', ht'⟩

end DeciENSSE.Core.Words.TwoWordInstance
