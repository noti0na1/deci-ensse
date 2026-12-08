import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import DeciENSSE.Tuple.Holes.JointExtension

/-! # Stopped coordinates of a hole

A coordinate `i` of a tuple `W` *stops* relative to a coordinate set `F` if every letter either
drives the endpoint of `W i` to the dead state or is blocked by a target in `F` (`Blocked`). A set
of *stopped coordinates* is witnessed by a linear ordering in which each coordinate stops relative
to the preceding ones (`Stopped`); the remaining coordinates are *moving*.

Every hole extends coordinatewise to a hole `U` with a maximal set `F` of stopped coordinates
(`exists_stopped_extension`). By maximality, every moving coordinate of `U` admits a letter that
keeps its run alive and is not blocked by `F`. By `joint_extension_iff`, all moving coordinates
can then be extended simultaneously by one letter per step while the stopped words remain fixed,
passing exclusively through holes (`SynchronousExtension`). Comparisons between moving coordinates
never block an extension because their targets grow synchronously.

## Main declarations

- `Stopped`: inductive certificate for sets of stopped coordinates.
- `SynchronousExtension`: infinite sequence extending all moving coordinates by one letter per step.
- `exists_stopped_extension`: every hole extends to a hole with a stopped set and a synchronous
  extension through holes.
- `SynchronousExtension.isHole_of_safe`: criterion ensuring that every step of a synchronous
  extension is a hole.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Readers.Table Finset

variable {α S : Type} {k : ℕ} {M : StructuralReader α S k} {W : Fin k → List α}

/-- `F` is a set of *stopped coordinates* of `W`: its elements can be ordered so that, for each
coordinate `i`, every letter either drives the endpoint of `W i` to the dead state or is blocked by
an earlier coordinate. -/
inductive Stopped (M : StructuralReader α S k) (W : Fin k → List α) : Finset (Fin k) → Prop
  /-- The empty set is stopped. -/
  | empty : Stopped M W ∅
  /-- A coordinate that stops relative to a stopped set may be inserted into it. -/
  | insert {F i} (prev : Stopped M W F) (fresh : i ∉ F)
      (stops : ∀ a, M.step (M.endState W i) a = M.dead ∨ ∃ j ∈ F, Blocked M W i a j) :
      Stopped M W (insert i F)

/-- Whether `F` is stopped depends only on the words at coordinates in `F`. -/
theorem Stopped.congr {F : Finset (Fin k)} (h : Stopped M W F) {V : Fin k → List α}
    (hw : ∀ i ∈ F, W i = V i) : Stopped M V F := by
  induction h with
  | empty => exact .empty
  | @insert F i _ hi hs ih =>
    have old j (hj : j ∈ F) := hw j (mem_insert_of_mem hj)
    have same := hw i (mem_insert_self ..)
    refine .insert (ih old) hi fun a => ?_
    rcases hs a with hd | ⟨j, hj, hb⟩
    · exact Or.inl ((endState_congr same : M.endState W i = M.endState V i) ▸ hd)
    · exact Or.inr ⟨j, hj, by simpa only [Blocked, ← same, ← old j hj] using hb⟩

/-- A *synchronous extension* of `W` with stopped coordinates `F`: a sequence of word tuples
starting at `W` such that each step appends one letter to every coordinate outside `F` and leaves
every coordinate in `F` unchanged. -/
structure SynchronousExtension (W : Fin k → List α) (F : Finset (Fin k)) where
  /-- The word tuple after `t` steps. -/
  words : ℕ → Fin k → List α
  /-- The sequence starts at `W`. -/
  initial : words 0 = W
  /-- Each step extends precisely the coordinates outside `F` by one letter. -/
  next : ∀ t, ∃ e : Fin k → Option α, (∀ i, e i = none ↔ i ∈ F) ∧
    words (t + 1) = extend (words t) e

/-- Every coordinate in `F` keeps its initial word at all steps. -/
theorem SynchronousExtension.fixed {F : Finset (Fin k)} (X : SynchronousExtension W F)
    {i : Fin k} (hi : i ∈ F) (t : ℕ) : X.words t i = W i := by
  induction t with
  | zero => rw [X.initial]
  | succ t ih =>
    obtain ⟨e, he, hnext⟩ := X.next t
    simp [hnext, extend, (he i).2 hi, ih]

/-- Every word in a synchronous extension has the corresponding initial word as a prefix. -/
theorem SynchronousExtension.prefix_words {F : Finset (Fin k)} (X : SynchronousExtension W F)
    (i : Fin k) (t : ℕ) : W i <+: X.words t i := by
  induction t with
  | zero => rw [X.initial]
  | succ t ih =>
    obtain ⟨_, _, hx⟩ := X.next t
    rw [hx]; exact ih.trans (List.prefix_append ..)

/-- After `t` steps, every moving coordinate has grown by exactly `t` letters. -/
theorem SynchronousExtension.length_words {F : Finset (Fin k)} (X : SynchronousExtension W F)
    {i : Fin k} (hi : i ∉ F) (t : ℕ) : (X.words t i).length = (W i).length + t := by
  induction t with
  | zero => simp [X.initial]
  | succ t ih =>
    obtain ⟨e, he, hx⟩ := X.next t
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt (he i).mp hi)
    simp [hx, extend, hb, ih, Nat.add_assoc]

/-- Every step of a synchronous extension of a hole is a hole provided that, at every step, all
coordinates remain eligible and every word is safe against all stopped targets. Moving targets
require no hypothesis because only fixed targets can block a one-letter extension. -/
theorem SynchronousExtension.isHole_of_safe [DecidableEq α] [DecidableEq S] {F : Finset (Fin k)}
    (X : SynchronousExtension W F) (hW : M.IsHole W)
    (live : ∀ t i, M.Eligible (X.words t) i)
    (safe : ∀ t i j, j ∈ F → SafeAgainst M (M.start i) (X.words t i) (M.start j) (W j)) :
    ∀ t, M.IsHole (X.words t)
  | 0 => by rwa [X.initial]
  | t + 1 => by
    obtain ⟨e, he, hx⟩ := X.next t
    rw [hx, joint_extension_iff (X.isHole_of_safe hW live safe t)]
    intro i a hi
    have hw : X.words (t + 1) i = X.words t i ++ [a] := by simp [hx, extend, hi]
    have hstate : M.endState (X.words (t + 1)) i = M.step (M.endState (X.words t) i) a := by
      simp only [endState, runPrefix, List.take_length, hw, runFrom_snoc]
    refine ⟨hstate ▸ (live (t + 1) i).runPrefix_ne (X.words (t + 1) i).length, ?_⟩
    rintro j hj ⟨u, v, s, hu, hv, hadm⟩
    have hj' := (he j).1 hj
    have hf := safe (t + 1) i j hj' u s v s (hw.trans hu)
      ((X.fixed hj' t).symm.trans hv) (List.prefix_refl _)
    exact Bool.false_ne_true (hf.symm.trans hadm)

/-- Every hole `W` extends coordinatewise to a hole `U` equipped with a set `F` of stopped
coordinates and a synchronous extension of `U` relative to `F` whose steps are all holes. -/
theorem exists_stopped_extension [DecidableEq α] [DecidableEq S] (hW : M.IsHole W) :
    ∃ (U : Fin k → List α) (F : Finset (Fin k)), (∀ i, W i <+: U i) ∧
      Stopped M U F ∧ ∃ X : SynchronousExtension U F, ∀ t, M.IsHole (X.words t) := by
  classical
  let feasible (F : Finset (Fin k)) := ∃ U, (∀ i, W i <+: U i) ∧ M.IsHole U ∧ Stopped M U F
  let sets := univ.filter feasible
  have hempty : ∅ ∈ sets := mem_filter.mpr ⟨mem_univ _, W, fun _ => List.prefix_refl _, hW, .empty⟩
  obtain ⟨F, hF, hmax⟩ := sets.exists_max_image card ⟨_, hempty⟩
  obtain ⟨U, hpre, hU, hstop⟩ := (mem_filter.mp hF).2
  -- By maximality of `F`, every moving coordinate of an extension of `U` keeping `F` stopped
  -- admits a live letter not blocked by any target in `F`.
  let P := {Y : Fin k → List α // (∀ i, W i <+: Y i) ∧ M.IsHole Y ∧ Stopped M Y F}
  have advance (Y : P) (i : Fin k) (hi : i ∉ F) : ∃ a,
      M.step (M.endState Y.val i) a ≠ M.dead ∧ ∀ j ∈ F, ¬ Blocked M Y.val i a j := by
    by_contra! hh
    have stops : ∀ a, M.step (M.endState Y.val i) a = M.dead ∨ ∃ j ∈ F, Blocked M Y.val i a j :=
      fun a => or_iff_not_imp_left.mpr (hh a)
    have hmem : insert i F ∈ sets := mem_filter.mpr ⟨mem_univ _, Y.val, Y.property.1,
      Y.property.2.1, .insert Y.property.2.2 hi stops⟩
    have := hmax _ hmem
    simp [card_insert_of_notMem hi] at this
  -- Extend all moving coordinates indefinitely by choosing such letters at each step.
  let letter (Y : P) (i : Fin k) : Option α :=
    if hi : i ∈ F then none else some (advance Y i hi).choose
  have fixed (Y : P) (i : Fin k) : letter Y i = none ↔ i ∈ F := by
    by_cases hi : i ∈ F <;> simp [letter, hi]
  have free (Y : P) : M.IsHole (extend Y.val (letter Y)) := by
    apply (joint_extension_iff Y.property.2.1 _).2
    intro i a ha
    by_cases hi : i ∈ F
    · simp [letter, hi] at ha
    · simp [letter, hi] at ha
      subst a
      exact ⟨(advance Y i hi).choose_spec.1, fun j hj =>
        (advance Y i hi).choose_spec.2 j ((fixed Y j).1 hj)⟩
  let step (Y : P) : P := ⟨extend Y.val (letter Y),
    fun i => (Y.property.1 i).trans (List.prefix_append ..), free Y,
    Y.property.2.2.congr fun i hi => by simp [extend, (fixed Y i).2 hi]⟩
  let seq (t : ℕ) : P := step^[t] ⟨U, hpre, hU, hstop⟩
  refine ⟨U, F, hpre, hstop, ⟨fun t => (seq t).val, rfl, fun t =>
    ⟨letter (seq t), fixed _, ?_⟩⟩, fun t => (seq t).property.2.1⟩
  exact congrArg Subtype.val (Function.iterate_succ_apply' step t _)

end DeciENSSE.Tuple.Holes
