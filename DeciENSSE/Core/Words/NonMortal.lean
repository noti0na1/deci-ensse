import Mathlib.Data.Fintype.Pigeonhole
import DeciENSSE.Core.Words.Streams
import DeciENSSE.Core.Words.TwoWordInstance

/-! # Safe paths and non-mortal continuations

Safe spine states split into mortal, branching, and thin states (`state_kinds`). Under forced
target heads, every hole factors at its first rejected cut into a pre-hole and a safe continuation
breaking all events and self-events (`hole_decomposition`). Safe infinite runs from a thin state
are precisely its bounded rays (`thin_isRay_iff`), and every survivor-free safe stream yields a
finite completion (`survivorFree_completes`).

## Main declarations

- `TwoWordInstance.Completes`, `TwoWordInstance.CompletesSelf`: finite continuations breaking all
  events and all self-events of a pre-hole.
- `TwoWordInstance.preHole_complete`, `TwoWordInstance.hole_decomposition`: pre-hole completion
  and factorization of a hole at its first rejected cut.
- `TwoWordInstance.state_kinds`: trichotomy of safe states into mortal, branching, and thin.
- `TwoWordInstance.IsRay`, `TwoWordInstance.thin_isRay_iff`: characterization of thin safe streams
  by bounded rays.
- `TwoWordInstance.survivorFree_completes`: finite completion from a survivor-free safe stream.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

namespace TwoWordInstance

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-! ## Overhangs, completions, and hole decomposition -/

section FinitePaths

/-- Suffix length difference for a cross comparison (nonnegative when `Cross u t s e` holds). -/
def offset (u t : Word α) (s e : ℕ) : ℕ := (u.length - s) - (t.length - e)

/-- The portion of the spine suffix extending beyond the target suffix. -/
def overhang (u t : Word α) (s e : ℕ) : Word α := (u.drop s).drop (t.length - e)

/-- A cross comparison factors the spine suffix into the target suffix and the overhang. -/
theorem cross_factor {u t : Word α} {s e : ℕ} (h : Cross u t s e) :
    u.drop s = t.drop e ++ overhang u t s e := by
  obtain ⟨z, hz⟩ := h.isPrefix
  simp [overhang, ← hz]

/-- The overhang length equals the offset between the compared suffixes. -/
theorem overhang_length (u t : Word α) (s e : ℕ) :
    (overhang u t s e).length = offset u t s e := by
  simp [overhang, offset, Nat.sub_sub]

/-- The offset never exceeds the spine length. -/
theorem offset_le_length (u t : Word α) (s e : ℕ) : offset u t s e ≤ u.length := by
  unfold offset
  omega

/-- A cross comparison is aligned if and only if its overhang is empty. -/
theorem cross_aligned_iff {u t : Word α} {s e : ℕ} (h : Cross u t s e) :
    Aligned u t s e ↔ overhang u t s e = [] := by
  constructor
  · intro ha
    have hf := cross_factor h
    rw [ha.drop_eq] at hf
    simpa using hf.symm
  · intro ho
    exact ⟨h.left_le, h.right_le, by simpa [ho] using cross_factor h⟩

/-- A non-aligned cross comparison has a nonempty overhang. -/
theorem overhang_ne_nil {u t : Word α} {s e : ℕ} (hc : Cross u t s e)
    (hn : ¬ Aligned u t s e) : overhang u t s e ≠ [] :=
  fun h => hn ((cross_aligned_iff hc).mpr h)

/-- The finite self-overlap condition expressing that extending by `θ` preserves a comparison. -/
def Keeps (u t : Word α) (s e : ℕ) (θ : Word α) : Prop :=
  θ.IsPrefix (overhang u t s e ++ θ)

/-- A safe word starts in a safe state. -/
theorem safeFrom_start {q : SA} {w : Word α} (h : I.SafeFrom q w) : q ∉ I.bad := by
  simpa using (I.safeFrom_iff.mp h) 0 (Nat.zero_le _)

/-- A safe word ends in a safe state. -/
theorem safeFrom_end {q : SA} {w : Word α} (h : I.SafeFrom q w) : I.A.runFrom q w ∉ I.bad := by
  simpa using (I.safeFrom_iff.mp h) w.length le_rfl

/-- Every prefix of a safe word is safe. -/
theorem safeFrom_prefix {q : SA} {u v : Word α} (h : I.SafeFrom q v)
    (hp : u.IsPrefix v) : I.SafeFrom q u := by
  obtain ⟨z, rfl⟩ := hp
  exact (I.safeFrom_append.mp h).1

/-- Every finite prefix of an infinitely safe stream is safe. -/
theorem infiniteSafe_prefix {q : SA} {ξ : ℕ → α} (h : I.InfiniteSafe q ξ) (n : ℕ) :
    I.SafeFrom q (streamPrefix ξ n) := by
  apply I.safeFrom_iff.mpr
  intro s hs
  simpa [streamPrefix_take ξ (by simpa using hs), ← LDFA.streamRun_eq] using h s

/-- Prepending a safe finite word to an infinitely safe continuation yields an infinitely safe
stream. -/
theorem infiniteSafe_prepend {q : SA} {w : Word α} {ξ : ℕ → α}
    (hw : I.SafeFrom q w) (hξ : I.InfiniteSafe (I.A.runFrom q w) ξ) :
    I.InfiniteSafe q (prepend w ξ) := by
  intro n
  by_cases hn : n ≤ w.length
  · have ht : streamPrefix (prepend w ξ) n = w.take n := by
      have htake := streamPrefix_take (prepend w ξ) hn
      simpa [prepend_prefix] using htake.symm
    simpa [LDFA.streamRun_eq, ht] using (I.safeFrom_iff.mp hw) n hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : w.length ≤ n)
    simpa [LDFA.streamRun_prepend] using hξ k

/-- Appending a continuation preserves an existing first rejected cut. -/
theorem firstRej_append {t : Word α} {j : ℕ} (hj : I.firstRej t = some j) (θ : Word α) :
    I.firstRej (t ++ θ) = some j := by
  obtain ⟨hr, hl, hmin⟩ := (I.firstRej_eq_some_iff t j).mp hj
  apply (I.firstRej_eq_some_iff _ _).mpr
  refine ⟨?_, by simp; omega, ?_⟩
  · simpa [LDFA.atCut_append _ _ _ hl] using hr
  · intro i hi
    simpa [LDFA.atCut_append _ _ _ (by omega : i ≤ t.length)] using hmin i hi

/-- A common finite suffix cancels on the right of a prefix comparison. -/
theorem prefix_append_cancel_common {x y θ : Word α}
    (h : (y ++ θ).IsPrefix (x ++ θ)) : y.IsPrefix x := by
  have hlen := h.length_le
  have hy : y.IsPrefix (x ++ θ) := (List.prefix_append y θ).trans h
  exact (List.isPrefix_append_of_length (by simp at hlen; omega)).mp hy

/-- Extending both words by `θ` preserves a cross comparison if and only if `θ` keeps it. -/
theorem cross_append_iff {u t θ : Word α} {s e : ℕ} (he : e ≤ t.length) :
    Cross (u ++ θ) (t ++ θ) s e ↔ Cross u t s e ∧ Keeps u t s e θ := by
  constructor
  · intro h
    have hl := h.isPrefix.length_le
    simp only [List.length_drop, List.length_append] at hl
    have hs : s ≤ u.length := by
      have hb := h.left_le
      simp only [List.length_append] at hb
      omega
    have hd : (t.drop e ++ θ).IsPrefix (u.drop s ++ θ) := by
      simpa [List.drop_append_of_le_length hs, List.drop_append_of_le_length he] using h.isPrefix
    have hc : Cross u t s e := ⟨hs, he, prefix_append_cancel_common hd⟩
    refine ⟨hc, ?_⟩
    rw [cross_factor hc, List.append_assoc, List.prefix_append_right_inj] at hd
    exact hd
  · rintro ⟨hc, hk⟩
    refine ⟨by have h1 := hc.left_le; simp; omega, by simp; omega, ?_⟩
    rw [List.drop_append_of_le_length hc.left_le, List.drop_append_of_le_length he,
      cross_factor hc, List.append_assoc, List.prefix_append_right_inj]
    exact hk

/-- Once `t` has a rejected cut, extending both words by `θ` preserves an event if and only if `θ`
keeps it (cuts introduced in `θ` lie past `firstRej t` and cannot create new events). -/
theorem event_append_iff {u t θ : Word α} {s e j : ℕ} (hj : I.firstRej t = some j) :
    I.Event (u ++ θ) (t ++ θ) s e ↔ I.Event u t s e ∧ Keeps u t s e θ := by
  have hja := I.firstRej_append hj θ
  have hjl := ((I.firstRej_eq_some_iff t j).mp hj).2.1
  constructor
  · rintro ⟨hc, ⟨j', hj', he⟩, hg⟩
    have hj'e : j' = j := by
      have hh : j = j' := by simpa [hja] using hj'
      exact hh.symm
    subst j'
    obtain ⟨hc, hk⟩ := (cross_append_iff (le_trans he hjl)).mp hc
    refine ⟨⟨hc, ⟨j, by simp [hj], he⟩, ?_⟩, hk⟩
    simpa [LDFA.atCut_append _ _ _ hc.left_le, LDFA.atCut_append _ _ _ hc.right_le] using hg
  · rintro ⟨⟨hc, he, hg⟩, hk⟩
    refine ⟨(cross_append_iff hc.right_le).mpr ⟨hc, hk⟩, ?_, ?_⟩
    · simpa [hja, hj] using he
    · simpa [LDFA.atCut_append _ _ _ hc.left_le, LDFA.atCut_append _ _ _ hc.right_le] using hg

/-- Once `t` has a rejected cut, extending `t` by `θ` preserves a self-event if and only if `θ`
keeps it. -/
theorem selfEvent_append_iff {t θ : Word α} {i k j : ℕ} (hj : I.firstRej t = some j) :
    I.SelfEvent (t ++ θ) i k ↔ I.SelfEvent t i k ∧ Keeps t t i k θ := by
  have hja := I.firstRej_append hj θ
  have hjl := ((I.firstRej_eq_some_iff t j).mp hj).2.1
  constructor
  · rintro ⟨hik, hc, ⟨j', hj', hk⟩, hg⟩
    have heq : j' = j := by simpa [hja] using hj'.symm
    subst j'
    obtain ⟨hc, hkeep⟩ := (cross_append_iff (le_trans hk hjl)).mp hc
    refine ⟨⟨hik, hc, ⟨j, by simp [hj], hk⟩, ?_⟩, hkeep⟩
    simpa [LDFA.atCut_append _ _ _ hc.left_le, LDFA.atCut_append _ _ _ hc.right_le] using hg
  · rintro ⟨⟨hik, hc, hk, hg⟩, hkeep⟩
    refine ⟨hik, (cross_append_iff hc.right_le).mpr ⟨hc, hkeep⟩, ?_, ?_⟩
    · simpa [hja, hj] using hk
    · simpa [LDFA.atCut_append _ _ _ hc.left_le, LDFA.atCut_append _ _ _ hc.right_le] using hg

/-- Self-events are strictly unaligned, so pre-holes need no aligned-comparison check for them. -/
theorem selfEvent_not_aligned {t : Word α} {i j : ℕ} (h : I.SelfEvent t i j) :
    ¬ Aligned t t i j := by
  intro ha
  have he := congrArg List.length ha.drop_eq
  simp only [List.length_drop] at he
  have hlt := h.lt
  have hle := ha.right_le
  omega

/-- Aligned comparisons are kept by every continuation. -/
theorem aligned_keeps {u t : Word α} {s e : ℕ} (h : Aligned u t s e) (θ : Word α) :
    Keeps u t s e θ := by
  have hc : Cross u t s e := ⟨h.left_le, h.right_le, h.drop_eq ▸ List.prefix_rfl⟩
  simp [Keeps, (cross_aligned_iff hc).mp h]

/-- Keeping a comparison is downward-closed under prefixes of the continuation. -/
theorem keeps_prefix {u t θ ψ : Word α} {s e : ℕ}
    (h : Keeps u t s e ψ) (hp : θ.IsPrefix ψ) : Keeps u t s e θ := by
  obtain ⟨z, rfl⟩ := hp
  unfold Keeps at *
  have hθ := (List.prefix_append θ z).trans h
  rw [← List.append_assoc] at hθ
  exact (List.isPrefix_append_of_length (by simp)).mp hθ

/-- Extending both words by a common suffix preserves every head event. -/
theorem headEvent_append {u t : Word α} {s e : ℕ} (h : I.HeadEvent u t s e) (θ : Word α) :
    I.HeadEvent (u ++ θ) (t ++ θ) s e := by
  refine ⟨⟨by have hs := h.aligned.left_le; simp; omega,
    by have he := h.aligned.right_le; simp; omega, ?_⟩, ?_⟩
  · simp [List.drop_append_of_le_length h.aligned.left_le,
      List.drop_append_of_le_length h.aligned.right_le, h.aligned.drop_eq]
  · simpa [LDFA.atCut_append _ _ _ h.aligned.left_le,
      LDFA.atCut_append _ _ _ h.aligned.right_le] using h.head

/-- Extending both words by a common suffix preserves existence of a head event. -/
theorem hasHeadEvent_append {u t : Word α} (h : I.HasHeadEvent u t) (θ : Word α) :
    I.HasHeadEvent (u ++ θ) (t ++ θ) := by
  obtain ⟨s, hs, e, he, hh⟩ := h
  refine ⟨s, by simp; omega, e, by simp; omega, I.headEvent_append hh θ⟩

/-- A safe continuation that breaks every event of `(u, t)`. -/
def Completes (u t θ : Word α) : Prop :=
  I.SafeFrom (I.A.run u) θ ∧ ∀ s e, I.Event u t s e → ¬ Keeps u t s e θ

/-- A continuation that breaks every self-event of `t`. -/
def CompletesSelf (t θ : Word α) : Prop :=
  ∀ i j, I.SelfEvent t i j → ¬ Keeps t t i j θ

/-- Completing a pre-hole by breaking all events and all self-events produces a hole. -/
theorem preHole_complete {u t θ : Word α} (hp : I.IsPreHole u t)
    (hc : I.Completes u t θ) (hs : I.CompletesSelf t θ) : I.IsHole (u ++ θ) (t ++ θ) := by
  refine ⟨I.safeFrom_append.mpr ⟨hp.safe, hc.1⟩, ?_, ?_, I.hasHeadEvent_append hp.hasHead θ,
    (I.noSelfEvent_iff _).mpr ?_⟩
  · simp [I.firstRej_append hp.firstRej_end θ]
  · intro s _ e _ he
    obtain ⟨he, hk⟩ := (I.event_append_iff hp.firstRej_end).mp he
    exact hc.2 s e he hk
  · intro i j he
    obtain ⟨he, hk⟩ := (I.selfEvent_append_iff hp.firstRej_end).mp he
    exact hs i j he hk

/-- Under forced target heads, every head cut lies at or before the first rejected cut. -/
theorem head_cut_le_firstRej {u t : Word α} {s e j : ℕ} (hf : I.ForcedHeads)
    (hh : I.HeadEvent u t s e) (hj : I.firstRej t = some j) : e ≤ j := by
  by_contra hn
  have he := hh.aligned.right_le
  have hproper : j < (t.take e).length := by simp; omega
  have hnrej := hf _ _ hh.head ⟨u.take s, rfl⟩ (t.take e) rfl j hproper
  have hr := ((I.firstRej_eq_some_iff t j).mp hj).1
  apply hnrej
  simpa [LDFA.atCut, List.take_take, Nat.min_eq_left (by omega : j ≤ e)] using hr

/-- If the first rejected cut of `t ++ θ` lies inside `t`, it is also the first rejected cut of
`t`. -/
theorem firstRej_of_append {t θ : Word α} {j : ℕ} (hj : I.firstRej (t ++ θ) = some j)
    (hl : j ≤ t.length) : I.firstRej t = some j := by
  obtain ⟨hr, _, hm⟩ := (I.firstRej_eq_some_iff _ _).mp hj
  apply (I.firstRej_eq_some_iff _ _).mpr
  refine ⟨?_, hl, ?_⟩
  · simpa [LDFA.atCut_append _ _ _ hl] using hr
  · intro i hi
    simpa [LDFA.atCut_append _ _ _ (by omega : i ≤ t.length)] using hm i hi

/-- A completed hole whose prefix retains the head event and rejects at its endpoint splits into a
pre-hole and its completion. -/
theorem preHole_of_completed_hole {u t θ : Word α} (hh : I.IsHole (u ++ θ) (t ++ θ))
    (hj : I.firstRej t = some t.length) (hd : I.HasHeadEvent u t) :
    I.IsPreHole u t ∧ I.Completes u t θ ∧ I.CompletesSelf t θ := by
  have hs := I.safeFrom_append.mp hh.safe
  have hb : ∀ s e, I.Event u t s e → ¬ Keeps u t s e θ := by
    intro s e he hk
    have hev := (I.event_append_iff hj).mpr ⟨he, hk⟩
    exact hh.noEvent s hev.cross.left_le e hev.cross.right_le hev
  refine ⟨⟨hs.1, hj, hd, ?_⟩, ⟨hs.2, hb⟩, ?_⟩
  · intro s _ e _ ⟨he, ha⟩
    exact hb s e he (aligned_keeps ha θ)
  · intro i j he hk
    exact (I.noSelfEvent_iff _).mp hh.noSelf i j ((I.selfEvent_append_iff hj).mpr ⟨he, hk⟩)

/-- Every hole factors at its first rejected cut into a pre-hole `(u₀, t₀)` and a common
continuation `θ` that completes it. -/
theorem hole_decomposition {u t : Word α} (hf : I.ForcedHeads) (hh : I.IsHole u t) :
    ∃ u₀ t₀ θ, u = u₀ ++ θ ∧ t = t₀ ++ θ ∧ θ = t.drop t₀.length ∧
      I.IsPreHole u₀ t₀ ∧ I.Completes u₀ t₀ θ ∧ I.CompletesSelf t₀ θ := by
  -- Extract the first rejected cut `j` and a head event `(s, e)` with `e ≤ j`.
  obtain ⟨j, hj⟩ : ∃ j, I.firstRej t = some j := Option.isSome_iff_exists.mp hh.hasRej
  obtain ⟨s, _, e, _, hd⟩ := hh.hasHead
  have hs := hd.aligned.left_le
  have he := hd.aligned.right_le
  have hej := I.head_cut_le_firstRej hf hd hj
  have hjt := ((I.firstRej_eq_some_iff t j).mp hj).2.1
  -- Split the aligned common suffix `σ = u.drop s = t.drop e` at offset `j - e`.
  let β := u.take s
  let γ := t.take e
  let σ := t.drop e
  have hu : u = β ++ σ := by simp [β, σ, ← hd.aligned.drop_eq]
  have ht : t = γ ++ σ := (List.take_append_drop e t).symm
  let u₀ := β ++ σ.take (j - e)
  let t₀ := γ ++ σ.take (j - e)
  let θ := σ.drop (j - e)
  have hsplitu : u = u₀ ++ θ := by simp [u₀, θ, List.append_assoc, hu]
  have hsplitt : t = t₀ ++ θ := by simp [t₀, θ, List.append_assoc, ht]
  have htl : t₀.length = j := by
    simp only [t₀, γ, σ, List.length_append, List.length_take, List.length_drop]
    omega
  have hβ : β.length = s := by simp [β, Nat.min_eq_left hs]
  have hγ : γ.length = e := by simp [γ, Nat.min_eq_left he]
  -- Verify that `(u₀, t₀)` retains the head event and rejects first at its endpoint `j`.
  have hhead : I.HasHeadEvent u₀ t₀ := by
    refine ⟨s, by simp [u₀, hβ], e, by omega, ⟨by simp [u₀, hβ], by omega, ?_⟩, ?_⟩
    · simp [u₀, t₀, ← hβ, ← hγ]
    · have hss : s ≤ u₀.length := by simp [u₀, hβ]
      have hee : e ≤ t₀.length := by omega
      simpa only [hsplitu, hsplitt, LDFA.atCut_append _ _ _ hss,
        LDFA.atCut_append _ _ _ hee] using hd.head
  have hhole : I.IsHole (u₀ ++ θ) (t₀ ++ θ) := by rwa [← hsplitu, ← hsplitt]
  have hj₀ : I.firstRej t₀ = some t₀.length := by
    rw [htl]
    exact I.firstRej_of_append (hsplitt ▸ hj) (by omega)
  obtain ⟨hp, hc, hg⟩ := I.preHole_of_completed_hole hhole hj₀ hhead
  refine ⟨u₀, t₀, θ, hsplitu, hsplitt, ?_, hp, hc, hg⟩
  rw [hsplitt, List.drop_left]

/-! ## Safe reachability, cycles, and state trichotomy -/

/-- Safe reachability is transitive. -/
theorem safeReachable_trans {q r v : SA} (hqr : I.SafeReachable q r)
    (hrv : I.SafeReachable r v) : I.SafeReachable q v := by
  obtain ⟨u, hu, rfl⟩ := hqr
  obtain ⟨w, hw, rfl⟩ := hrv
  exact ⟨u ++ w, I.safeFrom_append.mpr ⟨hu, hw⟩, LDFA.runFrom_append _ _ _ _⟩

/-- Every cyclic state is viable. -/
theorem cyclic_viable {q : SA} (hc : I.Cyclic q) : I.Viable q := by
  obtain ⟨w, hn, hw, he⟩ := hc
  have hp := List.length_pos_iff.mpr hn
  let f := fun i => I.A.runFrom q (w.take i)
  let T := (Finset.range w.length).image f
  refine ⟨T, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  have hi' := Finset.mem_range.mp hi
  refine ⟨(I.safeFrom_iff.mp hw) i (by omega), w[i], ?_⟩
  rw [← I.A.run_take_succ q w hi']
  by_cases hij : i + 1 < w.length
  · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hij, rfl⟩
  · have hlast : i + 1 = w.length := by omega
    simp only [hlast, List.take_length, he]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩

/-- A state that safely reaches a viable state is itself viable. -/
theorem viable_of_reachable {q r : SA} (hr : I.SafeReachable q r) (hv : I.Viable r) :
    I.Viable q := by
  obtain ⟨w, hw, rfl⟩ := hr
  obtain ⟨ξ, hξ⟩ := (I.viable_iff _).mp hv
  exact (I.viable_iff _).mpr ⟨prepend w ξ, I.infiniteSafe_prepend hw hξ⟩

/-- Safe reachability preserves mortality. -/
theorem mortal_reachable {q r : SA} (hq : I.Mortal q) (hr : I.SafeReachable q r) :
    I.Mortal r := by
  refine ⟨?_, fun hv => hq.2 (I.viable_of_reachable hr hv)⟩
  obtain ⟨w, hw, rfl⟩ := hr
  exact I.safeFrom_end hw

/-- Every safe state is mortal, branching, or thin. -/
theorem state_kinds {q : SA} (hq : q ∉ I.bad) :
    I.Mortal q ∨ I.Branching q ∨ I.Thin q := by
  classical
  by_cases hm : I.Mortal q
  · exact Or.inl hm
  · by_cases hb : I.Branching q
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨hq, hm, hb⟩)

/-- Any subsegment of a safe path is safe and connects the corresponding cut states. -/
theorem safe_segment {q : SA} {w : Word α} (hw : I.SafeFrom q w)
    {i j : ℕ} (hij : i ≤ j) :
    I.SafeFrom (I.A.runFrom q (w.take i)) ((w.drop i).take (j - i)) ∧
    I.A.runFrom (I.A.runFrom q (w.take i)) ((w.drop i).take (j - i)) =
      I.A.runFrom q (w.take j) := by
  have heq : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    simpa [Nat.add_sub_of_le hij] using (List.take_add (l := w) (i := i) (j := j - i))
  have hs := I.safeFrom_prefix hw (List.take_prefix j w)
  rw [heq, I.safeFrom_append] at hs
  exact ⟨hs.2, by rw [← LDFA.runFrom_append, ← heq]⟩

/-- Repeated states at distinct cuts of a safe path witness a safe cycle. -/
theorem cyclic_of_repeat {q : SA} {w : Word α} (hw : I.SafeFrom q w)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length)
    (he : I.A.runFrom q (w.take i) = I.A.runFrom q (w.take j)) :
    I.Cyclic (I.A.runFrom q (w.take i)) := by
  have hseg := I.safe_segment hw (by omega : i ≤ j)
  refine ⟨(w.drop i).take (j - i), ?_, hseg.1, hseg.2.trans he.symm⟩
  apply List.ne_nil_of_length_pos
  simp only [List.length_take, List.length_drop]
  omega

/-- By pigeonhole, any word of length at least `|SA|` repeats a spine state. -/
theorem path_repeat {q : SA} {w : Word α} (hl : Fintype.card SA ≤ w.length) :
    ∃ i j, i < j ∧ j ≤ w.length ∧
      I.A.runFrom q (w.take i) = I.A.runFrom q (w.take j) := by
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (w.length + 1) => I.A.runFrom q (w.take i)) (by simp; omega)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with hh | hh
  · exact ⟨i, j, hh, by have hj := j.isLt; omega, he⟩
  · exact ⟨j, i, hh, by have hi := i.isLt; omega, he.symm⟩

/-- Every safe path from a mortal state has length strictly less than `|SA|` and ends in a mortal
state. -/
theorem mortal_safe_word {q : SA} {w : Word α} (hq : I.Mortal q) (hw : I.SafeFrom q w) :
    w.length < Fintype.card SA ∧ I.Mortal (I.A.runFrom q w) := by
  refine ⟨?_, I.mortal_reachable hq ⟨w, hw, rfl⟩⟩
  by_contra hn
  obtain ⟨i, j, hij, hj, he⟩ := I.path_repeat (q := q) (by omega : Fintype.card SA ≤ w.length)
  have hc := I.cyclic_of_repeat hw hij hj he
  have hr : I.SafeReachable q (I.A.runFrom q (w.take i)) :=
    ⟨w.take i, I.safeFrom_prefix hw (List.take_prefix _ _), rfl⟩
  exact hq.2 (I.viable_of_reachable hr (I.cyclic_viable hc))

/-- Rotating a safe cycle by one letter yields a safe cycle at the successor state. -/
theorem cyclic_step {q : SA} {c : α} {v : Word α}
    (hw : I.SafeFrom q (c :: v)) (he : I.A.runFrom q (c :: v) = q) :
    I.Cyclic (I.A.step q c) := by
  have hs := I.safeFrom_cons.mp hw
  have hev : I.A.runFrom (I.A.step q c) v = q := he
  refine ⟨v ++ [c], by simp, I.safeFrom_append.mpr ⟨hs.2, ?_⟩, ?_⟩
  · rw [hev]
    exact I.safeFrom_prefix hw ⟨v, rfl⟩
  · rw [LDFA.runFrom_append, hev]
    rfl

/-- Every cyclic state reachable from a thin state has a unique safe outgoing letter, and that
transition remains cyclic. -/
theorem thin_cyclic_letter {q r : SA} (hq : I.Thin q) (hr : I.SafeReachable q r)
    (hc : I.Cyclic r) : ∃ c, I.A.step r c ∉ I.bad ∧ I.Cyclic (I.A.step r c) ∧
      ∀ d, I.A.step r d ∉ I.bad → d = c := by
  obtain ⟨w, hn, hw, he⟩ := hc
  cases w with
  | nil => exact (hn rfl).elim
  | cons c v =>
    have hs := I.safeFrom_start (I.safeFrom_cons.mp hw).2
    refine ⟨c, hs, I.cyclic_step hw he, ?_⟩
    intro d hd
    by_contra hdc
    exact hq.2.2 ⟨hq.1, r, hr, ⟨c :: v, by simp, hw, he⟩, c, d, Ne.symm hdc, hs, hd⟩

/-- Any safe path starting in a cyclic state reachable from a thin state stays cyclic. -/
theorem thin_cyclic_path {q r : SA} (hq : I.Thin q) (hr : I.SafeReachable q r)
    (hc : I.Cyclic r) {w : Word α} (hw : I.SafeFrom r w) :
    I.Cyclic (I.A.runFrom r w) := by
  induction w generalizing r with
  | nil => exact hc
  | cons c w ih =>
    have hs := I.safeFrom_cons.mp hw
    have hstep := I.safeFrom_start hs.2
    obtain ⟨d, _, hdcyc, hd⟩ := I.thin_cyclic_letter hq hr hc
    have hcd := hd c hstep
    have hc' : I.Cyclic (I.A.step r c) := hcd ▸ hdcyc
    apply ih (r := I.A.step r c) _ hc' hs.2
    exact I.safeReachable_trans hr ⟨[c], I.safeFrom_prefix hw ⟨w, rfl⟩, rfl⟩

/-- Every suffix of an infinitely safe stream is infinitely safe from its starting state. -/
theorem infiniteSafe_shift {q : SA} {ξ : ℕ → α} (hξ : I.InfiniteSafe q ξ) (k : ℕ) :
    I.InfiniteSafe (I.A.streamRun q ξ k) (fun i => ξ (k + i)) := by
  intro n
  simpa [streamRun_add] using hξ (k + n)

/-- A cyclic state reachable from a thin state admits at most one infinitely safe continuation. -/
theorem thin_cyclic_unique {q r : SA} (hq : I.Thin q) (hr : I.SafeReachable q r)
    (hc : I.Cyclic r) {ξ η : ℕ → α} (hξ : I.InfiniteSafe r ξ) (hη : I.InfiniteSafe r η) :
    ξ = η := by
  -- Every state reached along `ξ` is cyclic and reachable from `q`, hence has one safe letter.
  have unique (n : ℕ) {d d' : α} (hd : I.A.step (I.A.streamRun r ξ n) d ∉ I.bad)
      (hd' : I.A.step (I.A.streamRun r ξ n) d' ∉ I.bad) : d = d' := by
    have hp := I.infiniteSafe_prefix hξ n
    have hreach : I.SafeReachable q (I.A.streamRun r ξ n) := by
      rw [LDFA.streamRun_eq]
      exact I.safeReachable_trans hr ⟨streamPrefix ξ n, hp, rfl⟩
    have hcyc : I.Cyclic (I.A.streamRun r ξ n) := by
      rw [LDFA.streamRun_eq]
      exact I.thin_cyclic_path hq hr hc hp
    obtain ⟨c, _, _, hu⟩ := I.thin_cyclic_letter hq hreach hcyc
    exact (hu d hd).trans (hu d' hd').symm
  have hstates (n : ℕ) : I.A.streamRun r ξ n = I.A.streamRun r η n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := unique n (hξ (n + 1)) (by simpa [LDFA.streamRun, ← ih] using hη (n + 1))
      simp only [LDFA.streamRun, ih, h]
  funext n
  exact unique n (hξ (n + 1)) (by simpa [LDFA.streamRun, hstates n] using hη (n + 1))

end FinitePaths

/-! ## Bounded rays and survivor-free completions -/

/-- A bounded ray presentation of `ξ` from `q`: a safe prefix `α₀` and nonempty safe loop `l`
with `|α₀| + |l| ≤ |SA|` such that `ξ = α₀ l^ω`. -/
def IsRay (q : SA) (ξ : ℕ → α) : Prop :=
  ∃ α₀ l : Word α, ∃ hl : l ≠ [],
    α₀.length + l.length ≤ Fintype.card SA ∧
    I.SafeFrom q (α₀ ++ l) ∧ I.A.runFrom q (α₀ ++ l) = I.A.runFrom q α₀ ∧
    ξ = prepend α₀ (periodicStream l hl)

/-- Every infinitely safe stream from a thin state has a bounded ray representation. -/
theorem thin_isRay {q : SA} (hq : I.Thin q) {ξ : ℕ → α} (hξ : I.InfiniteSafe q ξ) :
    I.IsRay q ξ := by
  -- Find a state repeat within the first `|SA|` steps.
  let N := Fintype.card SA
  let w := streamPrefix ξ N
  have hw : I.SafeFrom q w := I.infiniteSafe_prefix hξ N
  obtain ⟨i, j, hij, hj, he⟩ := I.path_repeat (q := q) (w := w) (by simp [w, N])
  have hiN : i ≤ N := by simp only [w, length_streamPrefix] at hj; omega
  have hjN : j ≤ N := by simpa [w] using hj
  have htake (k : ℕ) (hk : k ≤ N) : w.take k = streamPrefix ξ k := by
    simpa only [w] using streamPrefix_take ξ hk
  have hs : I.A.streamRun q ξ i = I.A.streamRun q ξ j := by
    simpa [htake i hiN, htake j hjN, ← LDFA.streamRun_eq] using he
  -- Uniqueness on the cyclic component forces the tail from `i` to be `(j - i)`-periodic.
  have hc : I.Cyclic (I.A.streamRun q ξ i) := by
    simpa [htake i hiN, ← LDFA.streamRun_eq] using I.cyclic_of_repeat hw hij hj he
  have hr : I.SafeReachable q (I.A.streamRun q ξ i) := by
    rw [LDFA.streamRun_eq]
    exact ⟨streamPrefix ξ i, I.infiniteSafe_prefix hξ i, rfl⟩
  have ht : (fun k => ξ (i + k)) = (fun k => ξ (j + k)) :=
    I.thin_cyclic_unique hq hr hc (I.infiniteSafe_shift hξ i)
      (hs ▸ I.infiniteSafe_shift hξ j)
  have hper : StreamPeriod (fun k => ξ (i + k)) (j - i) := by
    intro k
    have hh := congrFun ht k
    change ξ (i + (k + (j - i))) = ξ (i + k)
    rw [show i + (k + (j - i)) = j + k by omega]
    exact hh.symm
  -- Assemble the transient `α₀` and loop `l`.
  let α₀ := streamPrefix ξ i
  let l := streamPrefix (fun k => ξ (i + k)) (j - i)
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by simp [l]; omega)
  have hal : α₀ ++ l = streamPrefix ξ j := by
    rw [← streamPrefix_add]
    congr 1
    omega
  refine ⟨α₀, l, hl, by simp [α₀, l]; omega, ?_, ?_, ?_⟩
  · rw [hal]
    exact I.infiniteSafe_prefix hξ j
  · simpa [hal, α₀, ← LDFA.streamRun_eq] using hs.symm
  · have htail : (fun k => ξ (i + k)) = periodicStream l hl :=
      streamPeriod_eq_periodicStream (by omega) hper
    funext k
    by_cases hk : k < i
    · simp [prepend, α₀, hk, streamPrefix]
    · have hh := congrFun htail (k - i)
      simpa [prepend, α₀, show ¬ k < i from hk, Nat.add_sub_of_le (by omega : i ≤ k)] using hh

/-- Repeating a nonempty safe cycle produces an infinitely safe stream. -/
theorem cycle_infiniteSafe {q : SA} {w : Word α} (hn : w ≠ [])
    (hw : I.SafeFrom q w) (he : I.A.runFrom q w = q) :
    I.InfiniteSafe q (periodicStream w hn) := by
  have hp := List.length_pos_iff.mpr hn
  have hprefix : IsStreamPrefix w (periodicStream w hn) := by
    rw [IsStreamPrefix, ← periodicStream_fixed hn, prepend_prefix]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : n ≤ w.length
    · rw [LDFA.streamRun_eq, streamPrefix_eq_take_of_isStreamPrefix hprefix hl]
      exact (I.safeFrom_iff.mp hw) n hl
    · have hlt : n - w.length < n := by omega
      have hle : w.length ≤ n := by omega
      have hr := LDFA.streamRun_prepend I.A q w (periodicStream w hn) (n - w.length)
      rw [periodicStream_fixed hn, Nat.add_sub_of_le hle, he] at hr
      rw [hr]
      exact ih _ hlt

/-- Every bounded ray is infinitely safe. -/
theorem isRay_safe {q : SA} {ξ : ℕ → α} (h : I.IsRay q ξ) : I.InfiniteSafe q ξ := by
  obtain ⟨α₀, l, hn, _, hw, he, rfl⟩ := h
  have hs := I.safeFrom_append.mp hw
  rw [LDFA.runFrom_append] at he
  exact I.infiniteSafe_prepend hs.1 (I.cycle_infiniteSafe hn hs.2 he)

/-- Safe infinite streams from a thin state are precisely its bounded rays. -/
theorem thin_isRay_iff {q : SA} (hq : I.Thin q) (ξ : ℕ → α) :
    I.InfiniteSafe q ξ ↔ I.IsRay q ξ := ⟨I.thin_isRay hq, I.isRay_safe⟩

/-- A cross comparison survives `ξ` if and only if every finite prefix of `ξ` keeps it. -/
theorem survives_iff_keeps {u t : Word α} {s e : ℕ} (hc : Cross u t s e) (ξ : ℕ → α) :
    Survives u t s e ξ ↔ ∀ n, Keeps u t s e (streamPrefix ξ n) := by
  constructor
  · intro h n
    have hext : Cross (u ++ streamPrefix ξ n) (t ++ streamPrefix ξ n) s e :=
      ⟨by have h1 := hc.left_le; simp; omega, by have h2 := hc.right_le; simp; omega, h n⟩
    exact ((cross_append_iff hc.right_le).mp hext).2
  · intro h n
    exact ((cross_append_iff hc.right_le).mpr ⟨hc, h n⟩).isPrefix

/-- An aligned comparison survives every stream. -/
theorem aligned_survives {u t : Word α} {s e : ℕ} (ha : Aligned u t s e) (ξ : ℕ → α) :
    Survives u t s e ξ := by
  have hc : Cross u t s e := ⟨ha.left_le, ha.right_le, ha.drop_eq ▸ List.prefix_rfl⟩
  exact (survives_iff_keeps hc ξ).mpr (fun _ => aligned_keeps ha _)

/-- A non-aligned cross comparison survives `ξ` if and only if `ξ` equals the periodic stream of
its overhang. -/
theorem survives_iff_periodic {u t : Word α} {s e : ℕ} (hc : Cross u t s e)
    (hn : ¬ Aligned u t s e) (ξ : ℕ → α) :
    Survives u t s e ξ ↔ ξ = periodicStream (overhang u t s e) (overhang_ne_nil hc hn) := by
  have ho := overhang_ne_nil hc hn
  rw [survives_iff_keeps hc]
  constructor
  · intro h
    funext i
    have hp := (periodic_prefix_iff ho).mp (h (i + 1))
    have hh := streamPrefix_iff.mp hp i (by simp)
    simpa only [streamPrefix, List.getElem_ofFn] using hh
  · rintro rfl n
    exact (periodic_prefix_iff ho).mpr (streamPrefix_self _ n)

/-- Any stream extending a finite completion is survivor-free for cross events. -/
theorem completes_survivorFree {u t w : Word α} {ξ : ℕ → α}
    (hc : I.Completes u t w) (hp : IsStreamPrefix w ξ) : I.SurvivorFree u t ξ := by
  intro s e he hs
  have hk := (survives_iff_keeps he.cross ξ).mp hs w.length
  rw [hp] at hk
  exact hc.2 s e he hk

/-- Any stream extending a finite self-completion is survivor-free for self-events. -/
theorem completesSelf_survivorFree {t w : Word α} {ξ : ℕ → α}
    (hc : I.CompletesSelf t w) (hp : IsStreamPrefix w ξ) : I.SelfSurvivorFree t ξ := by
  intro i j he hs
  have hk := (survives_iff_keeps he.cross ξ).mp hs w.length
  rw [hp] at hk
  exact hc i j he hk

/-- Finitely many cross comparisons that fail to survive `ξ` admit a single common breaking
prefix. -/
theorem exists_breaking_prefix {u t : Word α} {ξ : ℕ → α} (P : ℕ → ℕ → Prop)
    (hc : ∀ s e, P s e → Cross u t s e) (hf : ∀ s e, P s e → ¬ Survives u t s e ξ) :
    ∃ n, ∀ s e, P s e → ¬ Keeps u t s e (streamPrefix ξ n) := by
  classical
  let Q := Fin (u.length + 1) × Fin (t.length + 1)
  have hb (p : Q) : ∃ n, P p.1 p.2 → ¬ Keeps u t p.1 p.2 (streamPrefix ξ n) := by
    by_cases he : P p.1 p.2
    · have hn : ¬ ∀ n, Keeps u t p.1 p.2 (streamPrefix ξ n) := fun h =>
        hf _ _ he ((survives_iff_keeps (hc _ _ he) ξ).mpr h)
      obtain ⟨n, hn⟩ := not_forall.mp hn
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (he h).elim⟩
  choose n hn using hb
  refine ⟨Finset.univ.sup n, fun s e he hk => ?_⟩
  let p : Q := (⟨s, by have h1 := (hc s e he).left_le; omega⟩,
    ⟨e, by have h2 := (hc s e he).right_le; omega⟩)
  have hle : n p ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ p)
  exact hn p he (keeps_prefix hk (streamPrefix_prefix ξ hle))

/-- A safe stream that no event and no self-event survives has a finite prefix completing the
pair. -/
theorem survivorFree_completes {u t : Word α} {ξ : ℕ → α}
    (hs : I.InfiniteSafe (I.A.run u) ξ) (hf : I.SurvivorFree u t ξ)
    (hg : I.SelfSurvivorFree t ξ) :
    ∃ n, I.Completes u t (streamPrefix ξ n) ∧ I.CompletesSelf t (streamPrefix ξ n) := by
  obtain ⟨n, hn⟩ := exists_breaking_prefix (I.Event u t) (fun _ _ he => he.cross) hf
  obtain ⟨m, hm⟩ := exists_breaking_prefix (I.SelfEvent t) (fun _ _ he => he.cross) hg
  refine ⟨max n m, ⟨I.infiniteSafe_prefix hs _, fun s e he hk => ?_⟩, fun i j he hk => ?_⟩
  · exact hn s e he (keeps_prefix hk (streamPrefix_prefix ξ (le_max_left _ _)))
  · exact hm i j he (keeps_prefix hk (streamPrefix_prefix ξ (le_max_right _ _)))

/-- Safe reachability has a witness shorter than `|SA|`. -/
theorem exists_short_safeReachable {q r : SA} (hr : I.SafeReachable q r) :
    ∃ w, I.SafeFrom q w ∧ I.A.runFrom q w = r ∧ w.length < Fintype.card SA := by
  obtain ⟨w, hw, rfl⟩ := hr
  obtain ⟨v, hlen, hv, he⟩ := I.A.exists_short_safe_path _ q w hw
  exact ⟨v, hv, he, hlen⟩

/-- Every cyclic state has a nonempty safe cycle of length at most `|SA|`: retain the first letter
and shorten the remaining safe path back. -/
theorem exists_short_cycle {q : SA} (hc : I.Cyclic q) :
    ∃ w, w ≠ [] ∧ I.SafeFrom q w ∧ I.A.runFrom q w = q ∧ w.length ≤ Fintype.card SA := by
  obtain ⟨_ | ⟨c, v⟩, hn, hw, he⟩ := hc
  · exact (hn rfl).elim
  obtain ⟨hq, hv⟩ := I.safeFrom_cons.mp hw
  obtain ⟨v', hlen, hv', he'⟩ := I.A.exists_short_safe_path _ _ v hv
  exact ⟨c :: v', List.cons_ne_nil _ _, I.safeFrom_cons.mpr ⟨hq, hv'⟩, he'.trans he,
    by simp only [List.length_cons]; omega⟩

/-- Complete traversals of a cycle return to its starting state. -/
theorem cycle_streamRun_mul {q : SA} {w : Word α} (hn : w ≠ [])
    (he : I.A.runFrom q w = q) (k : ℕ) :
    I.A.streamRun q (periodicStream w hn) (k * w.length) = q := by
  induction k with
  | zero => simp [LDFA.streamRun]
  | succ k ih =>
    have hh := LDFA.streamRun_prepend I.A q w (periodicStream w hn) (k * w.length)
    rw [periodicStream_fixed hn, he] at hh
    simpa [Nat.succ_mul, Nat.add_comm, ih] using hh

end TwoWordInstance

end DeciENSSE.Core.Words
