import DeciENSSE.Core.Words.NonMortal

/-! # Extending a mortal spine to a safe dead end

A hole remains a hole when both words are extended by any common safe spine continuation
(`hole_append`). From a mortal state, every safe path has length strictly less than `|SA|`, so a
longest safe continuation exists and ends at a safe dead end where every next transition enters
`bad` (`exists_deadEnd_extension`). Consequently, every mortal hole extends to a hole ending at a
safe dead end (`exists_deadEnd_hole`).

## Main declarations

- `hole_append`: common safe extension preserves holes.
- `mortal_of_deadEnd`: a safe dead end is mortal.
- `exists_deadEnd_extension`, `exists_deadEnd_hole`: extending a mortal state or mortal hole to a
  safe dead end.
-/

namespace DeciENSSE.Core.Words.Marked

open Core.Words

variable {α SA SB SA' SB' : Type*}
  [Fintype SA] [Fintype SB] [Fintype SA'] [Fintype SB']
  [DecidableEq SA] [DecidableEq SB] [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-- Extending both words by a common safe continuation preserves holes, including across cuts
introduced in the extension. -/
theorem hole_append {u t θ : Word α} (h : I.IsHole u t) (safe : I.SafeFrom (I.A.run u) θ) :
    I.IsHole (u ++ θ) (t ++ θ) := by
  obtain ⟨hs, hJ, hc, hh, hn⟩ := h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hJ
  refine ⟨I.safeFrom_append.mpr ⟨hs, safe⟩, by simp [I.firstRej_append hj θ], ?_,
    I.hasHeadEvent_append hh θ, (I.noSelfEvent_iff _).mpr ?_⟩
  · intro s _ e _ he
    have h₀ := ((I.event_append_iff hj).mp he).1
    exact hc s h₀.cross.left_le e h₀.cross.right_le h₀
  · intro s e he
    exact (I.noSelfEvent_iff t).mp hn s e ((I.selfEvent_append_iff hj).mp he).1

/-- Any safe dead end is a mortal state (including over the empty alphabet). -/
theorem mortal_of_deadEnd {q : SA} (safe : q ∉ I.bad) (out : ∀ a, I.A.step q a ∈ I.bad) :
    I.Mortal q := by
  refine ⟨safe, ?_⟩
  rintro ⟨T, hq, closed⟩
  obtain ⟨a, ha⟩ := (closed q hq).2
  exact (closed _ ha).1 (out a)

/-- Choosing a longest safe continuation from a mortal state reaches a safe dead end where every
outgoing transition enters `bad`. -/
theorem exists_deadEnd_extension [Fintype α] [DecidableEq α] {q : SA} (hm : I.Mortal q) :
    ∃ θ, I.SafeFrom q θ ∧ ∀ x, I.A.step (I.A.runFrom q θ) x ∈ I.bad := by
  classical
  let F := (wordsUpTo (α := α) (Fintype.card SA)).filter (I.SafeFrom q)
  have empty : [] ∈ F := Finset.mem_filter.mpr ⟨by simp, I.safeFrom_nil.mpr hm.1⟩
  obtain ⟨θ, hθ, longest⟩ := Finset.exists_max_image F List.length ⟨[], empty⟩
  have safe := (Finset.mem_filter.mp hθ).2
  refine ⟨θ, safe, fun x => ?_⟩
  by_contra hn
  have hs : I.SafeFrom q (θ ++ [x]) :=
    I.safeFrom_append.mpr ⟨safe, I.safeFrom_cons.mpr ⟨I.safeFrom_end safe, I.safeFrom_nil.mpr hn⟩⟩
  have small := (I.mortal_safe_word hm hs).1
  have mem : θ ++ [x] ∈ F := Finset.mem_filter.mpr ⟨(mem_wordsUpTo ..).mpr small.le, hs⟩
  have hmax := longest _ mem
  simp at hmax

/-- Every mortal hole extends by a common suffix to a hole whose spine ends at a safe dead end. -/
theorem exists_deadEnd_hole [Fintype α] [DecidableEq α] {u t : Word α}
    (h : I.IsHole u t) (hm : I.Mortal (I.A.run u)) :
    ∃ θ, I.IsHole (u ++ θ) (t ++ θ) ∧ ∀ x, I.A.step (I.A.run (u ++ θ)) x ∈ I.bad := by
  obtain ⟨θ, hs, hθ⟩ := exists_deadEnd_extension I hm
  exact ⟨θ, hole_append I h hs, by simpa [LDFA.run_append] using hθ⟩

end DeciENSSE.Core.Words.Marked
