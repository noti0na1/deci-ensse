import DeciENSSE.Core.Words.NonMortalBound

/-! # The three cases of the hole problem

Under forced target heads, an instance has a hole if and only if it falls into a non-mortal case
(branching or thin with a survivor-free safe stream) or admits a mortal hole (`three_cases`).
Branching pre-holes are completed by a finite breaker (`preHole_breaker`), and thin pre-holes with
a survivor-free ray by a finite prefix of that ray (`isRay_completes`). Shortening the pre-hole
first yields polynomial total-length bounds for holes in the branching and aperiodic cases.

## Main declarations

- `TwoWordInstance.exists_breaker`, `TwoWordInstance.preHole_breaker`: finite breaker words from a
  branching state.
- `TwoWordInstance.thin_completion_stream`, `TwoWordInstance.three_cases`: extending non-mortal
  completions to survivor-free streams and the three-case theorem.
- `TwoWordInstance.isRay_completes`: finite completion from a survivor-free ray.
- `TwoWordInstance.exists_short_hole_of_branching`, `TwoWordInstance.exists_short_hole_of_isRay`,
  `TwoWordInstance.exists_short_hole_of_aperiodic`: short holes in the branching, ray, and
  aperiodic cases.
-/

namespace DeciENSSE.Core.Words.TwoWordInstance

variable {α : Type*}
variable {SA SB SA' SB' : Type*}
  [Fintype SA] [Fintype SB] [Fintype SA'] [Fintype SB']
  [DecidableEq SA] [DecidableEq SB] [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-! ## Branching breakers and the three-case decomposition -/

/-- From a branching state `q`, a single safe word `θ` of length at most `M + 3 * |SA|` breaks
every nonempty overhang of length at most `M`: reach a branching cycle, repeat it past the
Fine–Wilf threshold, and depart along the alternative safe letter. -/
theorem exists_breaker {q : SA} (hb : I.Branching q) (M : ℕ) :
    ∃ θ, I.SafeFrom q θ ∧ θ.length ≤ M + 3 * Fintype.card SA ∧
      ∀ o : Word α, o ≠ [] → o.length ≤ M → ¬ θ.IsPrefix (o ++ θ) := by
  classical
  -- Obtain a short path `α₀` to a branching cycle `l` and choose `n = k * |l| ≥ M + |l|`.
  obtain ⟨r, hr, hcyc, a, b, hab, ha, hb'⟩ := hb.2
  obtain ⟨α₀, hα, hαr, hαlen⟩ := I.exists_short_safeReachable hr
  obtain ⟨l, hln, hl, hlr, hllen⟩ := I.exists_short_cycle hcyc
  have hlpos := List.length_pos_iff.mpr hln
  let k := M / l.length + 2
  let n := k * l.length
  have hnlo : M + l.length ≤ n := by
    have hm := Nat.mod_lt M hlpos
    have hd := Nat.mod_add_div M l.length
    dsimp [n, k]
    rw [Nat.add_mul, Nat.mul_comm (M / l.length) l.length]
    omega
  have hnhi : n ≤ M + 2 * l.length := by
    have hd := Nat.mod_add_div M l.length
    dsimp [n, k]
    rw [Nat.add_mul, Nat.mul_comm (M / l.length) l.length]
    omega
  -- Depart from `l^ω` at position `n` via whichever of `a, b` differs from the periodic letter.
  let c := if a = periodicStream l hln n then b else a
  have hcne : c ≠ periodicStream l hln n := by
    dsimp [c]
    split_ifs with h
    · exact fun he => hab (h.trans he.symm)
    · exact h
  have hcsafe : I.A.step r c ∉ I.bad := by
    dsimp [c]
    split_ifs <;> assumption
  let θ := α₀ ++ streamPrefix (periodicStream l hln) n ++ [c]
  have hs := I.cycle_infiniteSafe hln hl hlr
  have hrun : I.A.runFrom r (streamPrefix (periodicStream l hln) n) = r := by
    rw [← LDFA.streamRun_eq]
    exact I.cycle_streamRun_mul hln hlr k
  refine ⟨θ, ?_, ?_, ?_⟩
  · apply I.safeFrom_append.mpr
    refine ⟨I.safeFrom_append.mpr ⟨hα, ?_⟩, ?_⟩
    · rw [hαr]
      exact I.infiniteSafe_prefix hs n
    · rw [LDFA.runFrom_append, hαr, hrun]
      exact I.safeFrom_cons.mpr ⟨I.safeFrom_start hl, I.safeFrom_nil.mpr hcsafe⟩
  · simp only [θ, List.length_append, length_streamPrefix, List.length_singleton]
    omega
  · intro o ho hlen hk
    exact periodic_departure_breaks ho hln α₀ n (by omega) c hcne
      ((periodic_prefix_iff ho).mp hk)

/-- Every pre-hole ending at a branching state admits a finite completion of length at most
`max |u| |t| + 3 * |SA|`. -/
theorem preHole_breaker {u t : Word α} (hp : I.IsPreHole u t)
    (hb : I.Branching (I.A.run u)) :
    ∃ θ, I.Completes u t θ ∧ I.CompletesSelf t θ ∧
      θ.length ≤ max u.length t.length + 3 * Fintype.card SA := by
  obtain ⟨θ, hs, hl, hbreak⟩ := I.exists_breaker hb (max u.length t.length)
  refine ⟨θ, ⟨hs, ?_⟩, ?_, hl⟩
  · intro s e he
    have ha : ¬ Aligned u t s e := fun ha =>
      hp.noAlignedEvent s he.cross.left_le e he.cross.right_le ⟨he, ha⟩
    apply hbreak _ (fun h => ha ((cross_aligned_iff he.cross).mpr h))
    rw [overhang_length]
    exact (offset_le_length _ _ _ _).trans (le_max_left _ _)
  · intro i j he
    apply hbreak _ (fun h => I.selfEvent_not_aligned he ((cross_aligned_iff he.cross).mpr h))
    rw [overhang_length]
    exact (offset_le_length _ _ _ _).trans (le_max_right _ _)

/-- A survivor-free safe stream completes a pre-hole to a hole. -/
theorem hasHole_of_survivorFree {u t : Word α} (hp : I.IsPreHole u t)
    {ξ : ℕ → α} (hs : I.InfiniteSafe (I.A.run u) ξ)
    (hf : I.SurvivorFree u t ξ) (hg : I.SelfSurvivorFree t ξ) : I.HasHole := by
  obtain ⟨n, hc, hg⟩ := I.survivorFree_completes hs hf hg
  exact ⟨u ++ streamPrefix ξ n, t ++ streamPrefix ξ n, I.preHole_complete hp hc hg⟩

/-- Any completion `θ` whose spine endpoint `I.A.run (u ++ θ)` is not mortal extends to an
infinitely safe survivor-free stream with prefix `θ`. -/
theorem thin_completion_stream {u t θ : Word α}
    (hc : I.Completes u t θ) (hg : I.CompletesSelf t θ)
    (hn : ¬ I.Mortal (I.A.run (u ++ θ))) :
    ∃ ξ, I.InfiniteSafe (I.A.run u) ξ ∧ I.SurvivorFree u t ξ ∧
      I.SelfSurvivorFree t ξ ∧ streamPrefix ξ θ.length = θ := by
  have hend : I.A.run (u ++ θ) = I.A.runFrom (I.A.run u) θ := I.A.run_append u θ
  have hv : I.Viable (I.A.runFrom (I.A.run u) θ) := by
    by_contra h
    exact hn (hend ▸ ⟨I.safeFrom_end hc.1, h⟩)
  obtain ⟨ξ, hξ⟩ := (I.viable_iff _).mp hv
  exact ⟨prepend θ ξ, I.infiniteSafe_prepend hc.1 hξ,
    I.completes_survivorFree hc (prepend_prefix θ ξ),
    I.completesSelf_survivorFree hg (prepend_prefix θ ξ), prepend_prefix θ ξ⟩

/-- Under forced target heads, every hole places the instance in a non-mortal case or is itself a
mortal hole. -/
theorem cases_of_hole (hf : I.ForcedHeads) (hh : I.HasHole) :
    I.NonMortalCase ∨ I.HasMortalHole := by
  obtain ⟨u, t, hh⟩ := hh
  obtain ⟨u₀, t₀, θ, rfl, -, -, hp, hc, hg⟩ := I.hole_decomposition hf hh
  have hend : I.A.run (u₀ ++ θ) = I.A.runFrom (I.A.run u₀) θ := I.A.run_append u₀ θ
  rcases I.state_kinds (I.safeFrom_end hp.safe) with hm | hb | hthin
  · exact Or.inr ⟨_, t, hh, hend ▸ I.mortal_reachable hm ⟨θ, hc.1, rfl⟩⟩
  · exact Or.inl ⟨u₀, t₀, hp, Or.inl hb⟩
  · by_cases hm : I.Mortal (I.A.run (u₀ ++ θ))
    · exact Or.inr ⟨_, t, hh, hm⟩
    · obtain ⟨ξ, hs, hf, hg, -⟩ := I.thin_completion_stream hc hg hm
      exact Or.inl ⟨u₀, t₀, hp, Or.inr ⟨hthin, ξ, hs, hf, hg⟩⟩

/-- **Three-case theorem:** under forced target heads, an instance has a hole if and only if it is
in a non-mortal case or has a mortal hole. -/
theorem three_cases (hf : I.ForcedHeads) : I.HasHole ↔ I.NonMortalCase ∨ I.HasMortalHole := by
  constructor
  · exact I.cases_of_hole hf
  · rintro (⟨u, t, hp, hb | ⟨_, ξ, hs, hf, hg⟩⟩ | ⟨u, t, hm⟩)
    · obtain ⟨θ, hc, hg, _⟩ := I.preHole_breaker hp hb
      exact ⟨u ++ θ, t ++ θ, I.preHole_complete hp hc hg⟩
    · exact I.hasHole_of_survivorFree hp hs hf hg
    · exact ⟨u, t, hm.1⟩

/-! ## Short holes in the branching, ray, and aperiodic cases -/

/-- A bounded survivor-free ray completes both events and self-events within prefix length
`max |u| |t| + |SA| - 1`. -/
theorem isRay_completes {u t : Word α} {ξ : ℕ → α}
    (hl : I.IsRay (I.A.run u) ξ) (hf : I.SurvivorFree u t ξ)
    (hg : I.SelfSurvivorFree t ξ) :
    I.Completes u t (streamPrefix ξ (max u.length t.length + Fintype.card SA - 1)) ∧
      I.CompletesSelf t (streamPrefix ξ (max u.length t.length + Fintype.card SA - 1)) := by
  have hsafe := I.infiniteSafe_prefix (I.isRay_safe hl)
    (max u.length t.length + Fintype.card SA - 1)
  obtain ⟨α₀, l, hln, hlen, _, _, rfl⟩ := hl
  refine ⟨⟨hsafe, fun s e he hk => ?_⟩, fun i j he hk => ?_⟩
  · apply isRay_breaking_prefix he.cross α₀ l hln (hf s e he)
    apply keeps_prefix hk
    apply streamPrefix_prefix
    have h1 := offset_le_length u t s e
    have h2 := le_max_left u.length t.length
    omega
  · apply isRay_breaking_prefix he.cross α₀ l hln (hg i j he)
    apply keeps_prefix hk
    apply streamPrefix_prefix
    have h1 := offset_le_length t t i j
    have h2 := le_max_right u.length t.length
    omega

/-- A pre-hole ending at a branching state yields a hole of total length at most
`4 * preHoleBound + 6 * |SA|`. -/
theorem exists_short_hole_of_branching {u t : Word α} (hp : I.IsPreHole u t)
    (hb : I.Branching (I.A.run u)) :
    ∃ v w, I.IsHole v w ∧ v.length + w.length ≤
      4 * preHoleBound (Fintype.card SA) (Fintype.card SB)
        (Fintype.card SA') (Fintype.card SB') + 6 * Fintype.card SA := by
  classical
  obtain ⟨v, w, hvw, he, hv, hw⟩ := I.exists_short_preHole {I.A.run u} hp (by simp)
  have heq : I.A.run v = I.A.run u := Finset.mem_singleton.mp he
  obtain ⟨θ, hc, hg, hlen⟩ := I.preHole_breaker hvw (heq ▸ hb)
  refine ⟨v ++ θ, w ++ θ, I.preHole_complete hvw hc hg, ?_⟩
  simp only [List.length_append]
  omega

/-- A pre-hole with words shorter than `K` completed by a survivor-free ray yields a hole of total
length at most `4 * K + 2 * |SA|`. -/
theorem exists_short_hole_of_isRay {u t : Word α} {ξ : ℕ → α} {K : ℕ}
    (hp : I.IsPreHole u t) (hl : I.IsRay (I.A.run u) ξ)
    (hf : I.SurvivorFree u t ξ) (hg : I.SelfSurvivorFree t ξ)
    (hu : u.length < K) (ht : t.length < K) :
    ∃ v w, I.IsHole v w ∧ v.length + w.length ≤ 4 * K + 2 * Fintype.card SA := by
  let θ := streamPrefix ξ (max u.length t.length + Fintype.card SA - 1)
  obtain ⟨hc, hg⟩ := I.isRay_completes hl hf hg
  refine ⟨u ++ θ, t ++ θ, I.preHole_complete hp hc hg, ?_⟩
  simp only [List.length_append, θ, length_streamPrefix]
  omega

/-- A pre-hole accompanied by a non-periodic ray yields a hole of total length at most
`4 * preHoleBound + 2 * |SA|` (shortening the pre-hole may change self-events, but none survives an
aperiodic stream). -/
theorem exists_short_hole_of_aperiodic {u t : Word α} {ξ : ℕ → α}
    (hp : I.IsPreHole u t) (hl : I.IsRay (I.A.run u) ξ)
    (hn : ¬ ∃ p, 0 < p ∧ StreamPeriod ξ p) :
    ∃ v w, I.IsHole v w ∧ v.length + w.length ≤
      4 * preHoleBound (Fintype.card SA) (Fintype.card SB)
        (Fintype.card SA') (Fintype.card SB') + 2 * Fintype.card SA := by
  classical
  obtain ⟨v, w, hvw, he, hv, hw⟩ := I.exists_short_preHole {I.A.run u} hp (by simp)
  have heq : I.A.run v = I.A.run u := Finset.mem_singleton.mp he
  exact I.exists_short_hole_of_isRay hvw (heq ▸ hl)
    (I.aperiodic_survivorFree hvw hn) (I.aperiodic_selfSurvivorFree hn) hv hw

end DeciENSSE.Core.Words.TwoWordInstance
