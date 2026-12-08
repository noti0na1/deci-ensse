import Mathlib.Data.Fintype.Powerset
import DeciENSSE.Core.Mixed.Horn.Duality
import DeciENSSE.Core.Mixed.Summaries.Signed
import DeciENSSE.Core.Mixed.Horn.Conditions
import DeciENSSE.Core.Words.LDFA

/-! # Leaf closure membership, deadness, and the shared target reader

The units of a leaf Horn system are its facts and its forbidden roots. The powerset automata of
`signedSys` characterize membership in `leastClosure` (`leastClosure_membership`) and reachability
of forbidden roots (`reach_forbiddenRoot_iff`).

A seed `(p, u)` is *unit-dead* (`UnitDead`) when some extension reaches a forbidden root or
collides with `leastClosure` at the opposite sign. A *self-event* (`SelfEvent`) occurs at strict
cuts `i < j` of `u` whose upper summaries meet after a sign flip. In a satisfiable system, a seed
is dead if and only if it is unit-dead or admits a self-event (`dead_iff_unit_or_self`). The shared
target automaton `targetDFA` tracks the antecedent and consequent upper summaries along a word
together with a latched fact-conflict flag.

## Main declarations

- `factReachableVariables`, `forbiddenPredecessors`, `leastClosure_membership`,
  `reach_forbiddenRoot_iff`: facts and forbidden roots via powerset summaries.
- `ReachesForbidden`, `MeetsFlippedFacts`, `ReachesFactConflict`: decidable summary predicates.
- `UnitDead`, `unitDead_iff_state`, `SelfEvent`, `dead_iff_unit_or_self`: seed deadness.
- `P_eq_empty_of_not_unitDead`, `reach_iff_cuts_of_not_unitDead`, `seedClosure_membership_of_live`:
  cut-based closure characterizations.
- `RootDead`, `condU_iff`, `head_prefix_rootDead`: consequent forbidden-root reachability.
- `TargetState`, `targetDFA`, `targetDFA_run`, `targetRej`, `targetUnit`, `targetSelfAdmit`:
  shared target reader for condition (U) and extraction.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {V : Type*}

/-! ## Prefix-hit helper and unit lists -/

/-- A predicate holds on some prefix of `w ++ [b]` if and only if it holds on some prefix of `w`
or on the full word `w ++ [b]`. -/
theorem exists_prefix_snoc {α : Type*} (H : List α → Prop) (w : List α) (b : α) :
    (∃ e ≤ (w ++ [b]).length, H ((w ++ [b]).take e)) ↔
      (∃ e ≤ w.length, H (w.take e)) ∨ H (w ++ [b]) := by
  constructor
  · rintro ⟨e, he, hh⟩
    by_cases h : e ≤ w.length
    · exact Or.inl ⟨e, h, by simpa [List.take_append_of_le_length h] using hh⟩
    · have heq : e = (w ++ [b]).length := by simp at he ⊢; omega
      subst e
      exact Or.inr (by simpa only [List.take_length] using hh)
  · rintro (⟨e, he, hh⟩ | hh)
    · exact ⟨e, by simp; omega, by simpa [List.take_append_of_le_length he] using hh⟩
    · exact ⟨(w ++ [b]).length, le_rfl, by simpa only [List.take_length] using hh⟩

/-- Facts of `χ`, listed as root leaf atoms. -/
def factList (χ : List (LitT n V)) : List (Config n V) :=
  χ.flatMap fun
    | .eqBot v => [(v, true, [])]
    | .eqTop v => [(v, false, [])]
    | _ => []

/-- Forbidden roots of `χ`, listed as root leaf atoms. -/
def forbiddenRoots (χ : List (LitT n V)) : List (Config n V) :=
  χ.flatMap fun
    | .fLe _ v => [(v, true, [])]
    | .leF v _ => [(v, false, [])]
    | _ => []

/-- `factList χ` enumerates precisely `Fact χ`. -/
@[simp] theorem mem_factList {χ : List (LitT n V)} {f : Config n V} :
    f ∈ factList χ ↔ Fact χ f := by
  constructor
  · intro h
    obtain ⟨l, hl, hf⟩ := List.mem_flatMap.mp h
    cases l <;> simp only [List.mem_singleton, List.not_mem_nil] at hf
    · subst f; exact .bot hl
    · subst f; exact .top hl
  · intro h
    cases h <;> apply List.mem_flatMap.mpr
    · exact ⟨_, ‹_›, by simp⟩
    · exact ⟨_, ‹_›, by simp⟩

/-- `forbiddenRoots χ` enumerates precisely `ForbiddenRoot χ`. -/
@[simp] theorem mem_forbiddenRoots {χ : List (LitT n V)} {r : Config n V} :
    r ∈ forbiddenRoots χ ↔ ForbiddenRoot χ r := by
  constructor
  · intro h
    obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp h
    cases l <;> simp only [List.mem_singleton, List.not_mem_nil] at hr
    · subst r; exact .fLe hl
    · subst r; exact .leF hl
  · intro h
    cases h <;> apply List.mem_flatMap.mpr
    · exact ⟨_, ‹_›, by simp⟩
    · exact ⟨_, ‹_›, by simp⟩

/-- Every fact sits at the empty path. -/
theorem Fact.word_nil {χ : List (LitT n V)} {f : Config n V} (h : Fact χ f) :
    f.2.2 = [] := by
  cases h <;> rfl

/-- Every forbidden root sits at the empty path. -/
theorem ForbiddenRoot.word_nil {χ : List (LitT n V)} {r : Config n V} (h : ForbiddenRoot χ r) :
    r.2.2 = [] := by
  cases h <;> rfl

/-- Opposite-sign summary intersection is symmetric. -/
theorem flip_inter_symm [DecidableEq V] {A B : Finset (V × Bool)} :
    (A ∩ B.map flipEmb).Nonempty ↔ (B ∩ A.map flipEmb).Nonempty := by
  have turn {A B : Finset (V × Bool)} (h : (A ∩ B.map flipEmb).Nonempty) :
      (B ∩ A.map flipEmb).Nonempty := by
    obtain ⟨r, hr⟩ := h
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hr
    exact ⟨flipV r, Finset.mem_inter.mpr ⟨mem_map_flip.mp hb,
      mem_map_flip.mpr (by simpa using ha)⟩⟩
  exact ⟨turn, turn⟩

/-! ## Summary reachability and seed deadness -/

section Summaries

variable [Fintype V] [DecidableEq V]
variable (c : Fin n → Bool) (χ : List (LitT n V))

/-- Signed variables reachable from facts via upper summaries. -/
def factReachableVariables : Finset (V × Bool) :=
  Automata.reachable (Automata.pstep (signedSys c χ)) (Finset.univ.filter fun x =>
    ∃ f ∈ factList χ, x ∈ Automata.up (signedSys c χ) (f.1, f.2.1))

/-- Signed variables lying below some forbidden root in the saturated relation `D`. -/
def forbiddenPredecessors : Finset (V × Bool) := Finset.univ.filter fun x =>
  ∃ r ∈ forbiddenRoots χ, (x, (r.1, r.2.1)) ∈ Automata.D (signedSys c χ)

variable {c χ}

/-- Membership in `factReachableVariables` is witnessed by a fact and a popped word. -/
theorem mem_factReachableVariables {x : V × Bool} : x ∈ factReachableVariables c χ ↔
    ∃ f β, Fact χ f ∧ x ∈ Automata.P (signedSys c χ) (f.1, f.2.1) β := by
  have hrun := (Automata.pstep_atomic (signedSys c χ)).run
  rw [factReachableVariables, (Automata.pstep_atomic _).mem_reachable]
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨y, hy, hxy⟩ := (hrun _ β x).mp hβ
    obtain ⟨f, hf, hfy⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨f, β, mem_factList.mp hf, (hrun _ β x).mpr ⟨y, hfy, hxy⟩⟩
  · rintro ⟨f, β, hf, hβ⟩
    obtain ⟨y, hy, hxy⟩ := (hrun _ β x).mp hβ
    exact ⟨β, (hrun _ β x).mpr ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, f, mem_factList.mpr hf, hy⟩, hxy⟩⟩

/-- Membership in `forbiddenPredecessors` is witnessed by a forbidden root above `x` in `D`. -/
theorem mem_forbiddenPredecessors {x : V × Bool} : x ∈ forbiddenPredecessors c χ ↔
    ∃ r, ForbiddenRoot χ r ∧ (x, (r.1, r.2.1)) ∈ Automata.D (signedSys c χ) := by
  simp [forbiddenPredecessors]

/-- An atom belongs to `leastClosure c χ` if and only if the lower summary of some prefix of its
path meets `factReachableVariables c χ`. -/
theorem leastClosure_membership {q : V} {s : Bool} {t : List (Fin n)} :
    (q, s, t) ∈ leastClosure c χ ↔ ∃ e ≤ t.length,
      (Automata.Q (signedSys c χ) (q, s) (t.take e) ∩ factReachableVariables c χ).Nonempty := by
  constructor
  · intro hm
    obtain ⟨⟨f, s', w⟩, hf, hr⟩ := mem_leastClosure.mp hm
    have hw := hf.word_nil
    dsimp at hw
    subst w
    obtain ⟨α, hα⟩ := reach_iff_moves.mp hr
    obtain ⟨i, _, e, he, _, r, hr⟩ := lowest_point_leaf.mp hα
    obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hr
    exact ⟨e, he, r, Finset.mem_inter.mpr ⟨hq,
      mem_factReachableVariables.mpr ⟨(f, s', []), α.take i, hf, hp⟩⟩⟩
  · rintro ⟨e, he, r, hr⟩
    obtain ⟨hq, hf⟩ := Finset.mem_inter.mp hr
    obtain ⟨⟨f, s', w⟩, β, hf, hp⟩ := mem_factReachableVariables.mp hf
    have hw := hf.word_nil
    dsimp at hw
    subst w
    apply mem_leastClosure.mpr
    refine ⟨(f, s', []), hf, reach_iff_moves.mpr ⟨β ++ t.drop e, ?_⟩⟩
    apply lowest_point_leaf.mpr
    refine ⟨β.length, by simp, e, he, by simp, r, ?_⟩
    simpa using Finset.mem_inter.mpr ⟨hp, hq⟩

/-- A seed reaches a forbidden root if and only if some extension's upper summary meets
`forbiddenPredecessors`. -/
theorem reach_forbiddenRoot_iff {p : V} {s : Bool} {u : List (Fin n)} :
    (∃ r, ForbiddenRoot χ r ∧ Reach c χ (p, s, u) r) ↔
      ∃ z, (Automata.P (signedSys c χ) (p, s) (u ++ z) ∩ forbiddenPredecessors c χ).Nonempty := by
  constructor
  · rintro ⟨⟨r, sr, w⟩, hr, hreach⟩
    have hw := hr.word_nil
    dsimp at hw
    subst w
    obtain ⟨z, hz⟩ := reach_iff_moves.mp hreach
    have hp := (mem_P_iff_moves (u ++ z)).mpr (moves_iff_signed.mp hz)
    exact ⟨z, (r, sr), Finset.mem_inter.mpr ⟨hp,
      mem_forbiddenPredecessors.mpr ⟨(r, sr, []), hr, Automata.D_refl _ _⟩⟩⟩
  · rintro ⟨z, r, hr⟩
    obtain ⟨hp, hforb⟩ := Finset.mem_inter.mp hr
    obtain ⟨⟨v, sv, w⟩, hv, hd⟩ := mem_forbiddenPredecessors.mp hforb
    have hw := hv.word_nil
    dsimp at hw
    subst w
    refine ⟨(v, sv, []), hv, reach_iff_moves.mpr ⟨z, ?_⟩⟩
    exact moves_iff_signed.mpr (((mem_P_iff_moves _).mp hp).trans (Automata.D_moves hd []))

variable (c χ)

/-- Run the upper powerset transition `pstep` starting from an arbitrary summary `S`. -/
def upperRun (S : Finset (V × Bool)) (w : List (Fin n)) : Finset (V × Bool) :=
  w.foldl (Automata.pstep (signedSys c χ)) S

/-- Some upper run from `S` meets `forbiddenPredecessors c χ` (`reachesForbidden_iff`). -/
def ReachesForbidden (S : Finset (V × Bool)) : Prop :=
  (Automata.reachable (Automata.pstep (signedSys c χ)) S ∩ forbiddenPredecessors c χ).Nonempty

/-- The sign-flipped summary `S` meets `factReachableVariables c χ`. -/
def MeetsFlippedFacts (S : Finset (V × Bool)) : Prop :=
  (S.map flipEmb ∩ factReachableVariables c χ).Nonempty

/-- Some upper run from `S` reaches a summary satisfying `MeetsFlippedFacts`
(`reachesFactConflict_iff`). -/
def ReachesFactConflict (S : Finset (V × Bool)) : Prop :=
  MeetsFlippedFacts c χ (Automata.reachable (Automata.pstep (signedSys c χ)) S)

/-- `ReachesForbidden` is decidable. -/
instance (S : Finset (V × Bool)) : Decidable (ReachesForbidden c χ S) :=
  inferInstanceAs
    (Decidable
      ((Automata.reachable (Automata.pstep (signedSys c χ)) S ∩
        forbiddenPredecessors c χ).Nonempty))

/-- `MeetsFlippedFacts` is decidable. -/
instance (S : Finset (V × Bool)) : Decidable (MeetsFlippedFacts c χ S) :=
  inferInstanceAs (Decidable ((S.map flipEmb ∩ factReachableVariables c χ).Nonempty))

/-- `ReachesFactConflict` is decidable. -/
instance (S : Finset (V × Bool)) : Decidable (ReachesFactConflict c χ S) :=
  inferInstanceAs
    (Decidable (MeetsFlippedFacts c χ (Automata.reachable (Automata.pstep (signedSys c χ)) S)))

variable {c χ} in
/-- `MeetsFlippedFacts` holds on `S` if and only if it holds on some singleton `{v} ⊆ S`. -/
theorem meetsFlippedFacts_iff_singleton {S : Finset (V × Bool)} :
    MeetsFlippedFacts c χ S ↔ ∃ v ∈ S, MeetsFlippedFacts c χ {v} := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hb, hp⟩ := Finset.mem_inter.mp hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨v, hv, _, Finset.mem_inter.mpr
      ⟨Finset.mem_map_of_mem _ (Finset.mem_singleton_self _), hp⟩⟩
  · rintro ⟨v, hv, b, hb⟩
    obtain ⟨hb, hp⟩ := Finset.mem_inter.mp hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
    obtain rfl := Finset.mem_singleton.mp hu
    exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hv, hp⟩⟩

/-- `ReachesForbidden` holds if and only if some finite word leads from `S` into
`forbiddenPredecessors`. -/
theorem reachesForbidden_iff (S : Finset (V × Bool)) :
    ReachesForbidden c χ S ↔ ∃ z, (upperRun c χ S z ∩ forbiddenPredecessors c χ).Nonempty := by
  simp only [ReachesForbidden, Finset.Nonempty, Finset.mem_inter,
    (Automata.pstep_atomic (signedSys c χ)).mem_reachable]
  exact ⟨fun ⟨x, ⟨z, hz⟩, hx⟩ => ⟨z, x, hz, hx⟩, fun ⟨z, x, hz, hx⟩ => ⟨x, ⟨z, hz⟩, hx⟩⟩

/-- `ReachesFactConflict` holds if and only if some finite word leads from `S` to a summary
satisfying `MeetsFlippedFacts`. -/
theorem reachesFactConflict_iff (S : Finset (V × Bool)) :
    ReachesFactConflict c χ S ↔ ∃ z, MeetsFlippedFacts c χ (upperRun c χ S z) := by
  rw [ReachesFactConflict, meetsFlippedFacts_iff_singleton]
  simp only [(Automata.pstep_atomic (signedSys c χ)).mem_reachable]
  constructor
  · rintro ⟨v, ⟨z, hz⟩, hv⟩
    exact ⟨z, meetsFlippedFacts_iff_singleton.mpr ⟨v, hz, hv⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨v, hv, hf⟩ := meetsFlippedFacts_iff_singleton.mp hz
    exact ⟨v, ⟨z, hv⟩, hf⟩

/-- Extending an upper summary by `z` via `upperRun` computes the upper summary of `u ++ z`. -/
@[simp] theorem upperRun_P (p : V × Bool) (u z : List (Fin n)) :
    upperRun c χ (Automata.P (signedSys c χ) p u) z =
      Automata.P (signedSys c χ) p (u ++ z) := List.foldl_append.symm

/-- Unit deadness of a seed `(p, u)`: some extension reaches a forbidden root, or `leastClosure`
contains the opposite atom at some extension. -/
def UnitDead (p : V × Bool) (u : List (Fin n)) : Prop :=
  (∃ z, (Automata.P (signedSys c χ) p (u ++ z) ∩ forbiddenPredecessors c χ).Nonempty) ∨
    ∃ δ, (p.1, !p.2, u ++ δ) ∈ leastClosure c χ

/-- A self-event at strict cuts `i < j` of `u`: `u.drop j` is a prefix of `u.drop i`, and the
upper summaries at `i` and `j` intersect after a sign flip. -/
def SelfEvent (p : V × Bool) (u : List (Fin n)) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ u.length ∧ (u.drop j).IsPrefix (u.drop i) ∧
    (Automata.P (signedSys c χ) p (u.take i) ∩
      (Automata.P (signedSys c χ) p (u.take j)).map flipEmb).Nonempty

variable {c χ}

/-- Membership of the opposite atom in `leastClosure` is equivalent to `MeetsFlippedFacts` on the
upper summary of some prefix. -/
theorem leastClosure_flip_membership {p : V × Bool} {t : List (Fin n)} :
    (p.1, !p.2, t) ∈ leastClosure c χ ↔
      ∃ e ≤ t.length, MeetsFlippedFacts c χ (Automata.P (signedSys c χ) p (t.take e)) := by
  rw [leastClosure_membership]
  change (∃ e ≤ t.length,
    (Automata.Q (signedSys c χ) (flipV p) (t.take e) ∩ factReachableVariables c χ).Nonempty) ↔ _
  simp only [Q_flip, MeetsFlippedFacts]

/-- Unit deadness descends to prefixes. -/
theorem unitDead_prefix {p : V × Bool} {u v : List (Fin n)} :
    UnitDead c χ p (u ++ v) → UnitDead c χ p u := by
  rintro (⟨z, hz⟩ | ⟨δ, hδ⟩)
  · exact Or.inl ⟨v ++ z, by simpa [List.append_assoc] using hz⟩
  · exact Or.inr ⟨v ++ δ, by simpa [List.append_assoc] using hδ⟩

/-- Finite-state characterization of `UnitDead` via `ReachesForbidden`, `ReachesFactConflict`, and
a past-hit check on prefixes. -/
theorem unitDead_iff_state {p : V × Bool} {u : List (Fin n)} :
    UnitDead c χ p u ↔
      ReachesForbidden c χ (Automata.P (signedSys c χ) p u) ∨
      ReachesFactConflict c χ (Automata.P (signedSys c χ) p u) ∨
      ∃ e ≤ u.length, MeetsFlippedFacts c χ (Automata.P (signedSys c χ) p (u.take e)) := by
  rw [reachesForbidden_iff, reachesFactConflict_iff]
  simp only [upperRun_P]
  constructor
  · rintro (hn | ⟨δ, hδ⟩)
    · exact Or.inl hn
    obtain ⟨e, he, hh⟩ := leastClosure_flip_membership.mp hδ
    by_cases h : e ≤ u.length
    · exact Or.inr (Or.inr ⟨e, h, by simpa [List.take_append_of_le_length h] using hh⟩)
    · exact Or.inr (Or.inl ⟨δ.take (e - u.length), by
        simpa [List.take_append, List.take_of_length_le (by omega : u.length ≤ e)] using hh⟩)
  · rintro (hn | ⟨z, hz⟩ | ⟨e, he, hh⟩)
    · exact Or.inl hn
    · exact Or.inr ⟨z, leastClosure_flip_membership.mpr
        ⟨(u ++ z).length, le_rfl, by simpa only [List.take_length] using hz⟩⟩
    · exact Or.inr ⟨[], leastClosure_flip_membership.mpr ⟨e, by simpa using he, by simpa using hh⟩⟩

/-- Nonemptiness of upper summaries descends to prefixes. -/
theorem P_nonempty_prefix {p : V × Bool} {u v : List (Fin n)}
    (hp : u.IsPrefix v) (h : (Automata.P (signedSys c χ) p v).Nonempty) :
    (Automata.P (signedSys c χ) p u).Nonempty := by
  obtain ⟨z, rfl⟩ := hp
  by_contra hn
  have he := P_append_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hn) z
  simp [he] at h

/-- Every proper prefix of a word with nonempty upper summary already meets
`forbiddenPredecessors`. -/
theorem P_proper_prefix_forbidden {p : V × Bool} {γ : List (Fin n)} {i : ℕ}
    (h : (Automata.P (signedSys c χ) p γ).Nonempty) (hi : i < γ.length) :
    (Automata.P (signedSys c χ) p (γ.take i) ∩ forbiddenPredecessors c χ).Nonempty := by
  have hnext := P_nonempty_prefix (List.take_prefix (i + 1) γ) h
  rw [List.take_succ_eq_append_getElem hi] at hnext
  obtain ⟨r, hr, hforb⟩ := exists_forbiddenRoot_of_P_snoc_nonempty hnext
  exact ⟨r, Finset.mem_inter.mpr ⟨hr,
    mem_forbiddenPredecessors.mpr ⟨(r.1, r.2, []), hforb, Automata.D_refl _ _⟩⟩⟩

/-- Unit-dead seeds are not live. -/
theorem unitDead_not_live {p : V × Bool} {u : List (Fin n)} (h : UnitDead c χ p u) :
    ¬ Live c χ (p.1, p.2, u) := by
  rintro ⟨S, hS, hp⟩
  rcases h with hn | ⟨δ, hδ⟩
  · obtain ⟨r, hr, hreach⟩ := reach_forbiddenRoot_iff.mpr hn
    exact hS.avoids (hreach.mem_of_closed hS.closed hp) hr
  · exact hS.consistent.not_flip
      ((reach_extend p.1 p.2 u δ).mem_of_closed hS.closed hp) (leastClosure_subset hS hδ)

/-- Strictly past a cut that is not unit-dead, upper summaries are empty. -/
theorem P_eq_empty_of_not_unitDead {p : V × Bool} {u : List (Fin n)} {J j : ℕ}
    (hJ : ¬ UnitDead c χ p (u.take J)) (hj : J < j) (hju : j ≤ u.length) :
    Automata.P (signedSys c χ) p (u.take j) = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro h
  have hn := P_proper_prefix_forbidden h (show J < (u.take j).length by simp; omega)
  exact hJ (Or.inl ⟨[], by simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)] using hn⟩)

/-- For a seed that is not unit-dead, every cut of an extension with nonempty upper summary lies
inside `u`. -/
theorem cut_le_of_not_unitDead {p : V × Bool} {u α : List (Fin n)} {i : ℕ}
    (hdead : ¬ UnitDead c χ p u) (hi : i ≤ (u ++ α).length)
    (hp : (Automata.P (signedSys c χ) p ((u ++ α).take i)).Nonempty) :
    i ≤ u.length := by
  by_contra hn
  have hh := P_proper_prefix_forbidden hp
    (show u.length < ((u ++ α).take i).length by
      rw [List.length_take, Nat.min_eq_left hi]; omega)
  exact hdead (Or.inl ⟨[], by
    simpa [List.take_take, Nat.min_eq_left (by omega : u.length ≤ i)] using hh⟩)

/-- Matching prefix summaries at comparable suffixes witness clause reachability. -/
theorem reach_of_cuts {p q : V × Bool} {u t : List (Fin n)} {i e : ℕ}
    (hi : i ≤ u.length) (he : e ≤ t.length)
    (hpre : (u.drop i).IsPrefix (t.drop e))
    (hg : (Automata.P (signedSys c χ) p (u.take i) ∩
      Automata.Q (signedSys c χ) q (t.take e)).Nonempty) :
    Reach c χ (p.1, p.2, u) (q.1, q.2, t) := by
  obtain ⟨α, hα⟩ := hpre
  apply reach_iff_moves.mpr
  refine ⟨α, lowest_point_leaf.mpr ⟨i, by simp; omega, e, he, ?_, ?_⟩⟩
  · simpa [List.drop_append_of_le_length hi] using hα
  · simpa [List.take_append_of_le_length hi] using hg

/-- For a seed that is not unit-dead, clause reachability is characterized by matching cuts inside
`u` and `t`. -/
theorem reach_iff_cuts_of_not_unitDead {p q : V × Bool} {u t : List (Fin n)}
    (hd : ¬ UnitDead c χ p u) :
    Reach c χ (p.1, p.2, u) (q.1, q.2, t) ↔
      ∃ i ≤ u.length, ∃ e ≤ t.length, (u.drop i).IsPrefix (t.drop e) ∧
        (Automata.P (signedSys c χ) p (u.take i) ∩
          Automata.Q (signedSys c χ) q (t.take e)).Nonempty := by
  constructor
  · intro hr
    obtain ⟨α, hα⟩ := reach_iff_moves.mp hr
    obtain ⟨i, hi, e, he, hdrops, r, hr⟩ := lowest_point_leaf.mp hα
    obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hr
    have hib := cut_le_of_not_unitDead hd hi ⟨r, hp⟩
    refine ⟨i, hib, e, he, ⟨α, ?_⟩, r, Finset.mem_inter.mpr ⟨?_, hq⟩⟩
    · simpa [List.drop_append_of_le_length hib] using hdrops
    · simpa [List.take_append_of_le_length hib] using hp
  · rintro ⟨i, hi, e, he, hp, hg⟩
    exact reach_of_cuts hi he hp hg

/-- Cut-based characterization of membership in the singleton closure of a live seed. -/
theorem seedClosure_membership_of_live {p q : V} {s s' : Bool} {u t : List (Fin n)}
    (hlive : Live c χ (p, s, u)) :
    (q, s', t) ∈ seedClosure c χ (p, s, u) ↔ (q, s', t) ∈ leastClosure c χ ∨
      ∃ i ≤ u.length, ∃ e ≤ t.length, (u.drop i).IsPrefix (t.drop e) ∧
        (Automata.P (signedSys c χ) (p, s) (u.take i) ∩
          Automata.Q (signedSys c χ) (q, s') (t.take e)).Nonempty := by
  rw [mem_seedClosure, reach_iff_cuts_of_not_unitDead (p := (p, s)) (q := (q, s'))
    (fun h => unitDead_not_live h hlive)]

/-- By sign coherence, upper summaries at the same cut never intersect after a sign flip. -/
theorem self_admit_ne {p : V × Bool} {u : List (Fin n)} {i j : ℕ}
    (hg : (Automata.P (signedSys c χ) p (u.take i) ∩
      (Automata.P (signedSys c χ) p (u.take j)).map flipEmb).Nonempty) : i ≠ j := by
  rintro rfl
  obtain ⟨r, hr⟩ := hg
  obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hr
  have h₁ := sign_coherent hp
  have h₂ := sign_coherent (mem_map_flip.mp hq)
  change (!r.2) = _ at h₂
  rw [← h₁] at h₂
  cases r.2 <;> simp at h₂

/-- Every self-event yields a derivation from `(p, u)` to an opposite-signed extension. -/
theorem selfEvent_return {p : V × Bool} {u : List (Fin n)} {i j : ℕ}
    (h : SelfEvent c χ p u i j) :
    ∃ δ, Reach c χ (p.1, p.2, u) (p.1, !p.2, u ++ δ) := by
  obtain ⟨hij, hj, ⟨δ, hδ⟩, hg⟩ := h
  refine ⟨δ, reach_of_cuts (p := p) (q := flipV p) (i := i)
    (Nat.le_trans (Nat.le_of_lt hij) hj)
    (show j ≤ (u ++ δ).length by simp; omega) ?_ ?_⟩
  · rw [List.drop_append_of_le_length hj, hδ]
  · rw [List.take_append_of_le_length hj, Q_flip]
    exact hg

/-- For a seed that is not unit-dead, any return to an opposite-signed extension yields a strict
self-event. -/
theorem return_selfEvent_of_not_unitDead {p : V × Bool} {u δ : List (Fin n)}
    (hd : ¬ UnitDead c χ p u)
    (hr : Reach c χ (p.1, p.2, u) (p.1, !p.2, u ++ δ)) :
    ∃ i j, SelfEvent c χ p u i j := by
  obtain ⟨α, hα⟩ := reach_iff_moves.mp hr
  obtain ⟨i, hi, j, hj, heq, r, hg⟩ := lowest_point_leaf.mp hα
  obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hg
  change r ∈ Automata.Q (signedSys c χ) (flipV p) ((u ++ δ).take j) at hq
  rw [Q_flip, mem_map_flip] at hq
  have hib := cut_le_of_not_unitDead hd hi ⟨r, hp⟩
  have hjb := cut_le_of_not_unitDead hd hj ⟨flipV r, hq⟩
  rw [List.take_append_of_le_length hib] at hp
  rw [List.take_append_of_le_length hjb] at hq
  rw [List.drop_append_of_le_length hib, List.drop_append_of_le_length hjb] at heq
  have hadm : (Automata.P (signedSys c χ) p (u.take i) ∩
      (Automata.P (signedSys c χ) p (u.take j)).map flipEmb).Nonempty :=
    ⟨r, Finset.mem_inter.mpr ⟨hp, mem_map_flip.mpr hq⟩⟩
  have hne := self_admit_ne hadm
  have pi : (u.drop i).IsPrefix (u.drop i ++ α) := List.prefix_append _ _
  have pj : (u.drop j).IsPrefix (u.drop i ++ α) := heq.symm ▸ List.prefix_append _ _
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hjb, List.prefix_of_prefix_length_le pj pi (by simp; omega), hadm⟩
  · exact ⟨j, i, hji, hib, List.prefix_of_prefix_length_le pi pj (by simp; omega),
      flip_inter_symm.mp hadm⟩

/-- In a satisfiable system, a seed is dead if and only if it is unit-dead or has a self-event. -/
theorem dead_iff_unit_or_self
    (hsat : Avoids χ (leastClosure c χ) ∧ Consistent (leastClosure c χ))
    {p : V × Bool} {u : List (Fin n)} :
    ¬ Live c χ (p.1, p.2, u) ↔ UnitDead c χ p u ∨ ∃ i j, SelfEvent c χ p u i j := by
  classical
  rw [dead_iff hsat]
  constructor
  · rintro (hn | hm | ⟨δ, hr⟩)
    · exact Or.inl (Or.inl (reach_forbiddenRoot_iff.mp hn))
    · exact Or.inl (Or.inr hm)
    · by_cases hd : UnitDead c χ p u
      · exact Or.inl hd
      · exact Or.inr (return_selfEvent_of_not_unitDead hd hr)
  · rintro ((hn | hm) | ⟨i, j, hs⟩)
    · exact Or.inl (reach_forbiddenRoot_iff.mpr hn)
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (selfEvent_return hs))

/-- An upper run from `S` is the union of the upper runs from the elements of `S`. -/
theorem mem_upperRun_iff {S : Finset (V × Bool)} {w : List (Fin n)} {y : V × Bool} :
    y ∈ upperRun c χ S w ↔ ∃ x ∈ S, y ∈ upperRun c χ {x} w :=
  (Automata.pstep_atomic (signedSys c χ)).run S w y

/-- `MeetsFlippedFacts` on an upper run is witnessed by a single starting element of `S`. -/
theorem meetsFlippedFacts_upperRun_iff {S : Finset (V × Bool)} {w : List (Fin n)} :
    MeetsFlippedFacts c χ (upperRun c χ S w) ↔
      ∃ x ∈ S, MeetsFlippedFacts c χ (upperRun c χ {x} w) := by
  rw [meetsFlippedFacts_iff_singleton]
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain ⟨x, hx, hxy⟩ := mem_upperRun_iff.mp hy
    exact ⟨x, hx, meetsFlippedFacts_iff_singleton.mpr ⟨y, hxy, hf⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, hf⟩ := meetsFlippedFacts_iff_singleton.mp h
    exact ⟨y, mem_upperRun_iff.mpr ⟨x, hx, hy⟩, hf⟩

end Summaries

/-! ## Consequent forbidden roots and the shared target reader -/

section Visible

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- Consequent root-deadness: some extension of the visible seed `(p, u)` reaches a forbidden root
of `ψ`. -/
def RootDead (p : X × Bool) (u : List (Fin n)) : Prop :=
  ∃ z, (Automata.P (signedSys c ψ) (.inl p.1, p.2) (u ++ z) ∩ forbiddenPredecessors c ψ).Nonempty

/-- `RootDead` is equivalent to `ReachesForbidden` on the consequent upper summary. -/
theorem rootDead_iff_state (p : X × Bool) (u : List (Fin n)) :
    RootDead c ψ p u ↔ ReachesForbidden c ψ (Automata.P (signedSys c ψ) (.inl p.1, p.2) u) := by
  rw [reachesForbidden_iff]
  simp only [upperRun_P, RootDead]

/-- `RootDead` is equivalent to clause reachability of a forbidden root of `ψ`. -/
theorem rootDead_iff_reach_forbiddenRoot (p : X × Bool) (u : List (Fin n)) :
    RootDead c ψ p u ↔ ∃ r, ForbiddenRoot ψ r ∧ Reach c ψ (.inl p.1, p.2, u) r :=
  reach_forbiddenRoot_iff.symm

variable {c φ ψ}

/-- Consequent root-deadness descends to prefixes. -/
theorem rootDead_prefix {p : X × Bool} {u v : List (Fin n)} :
    RootDead c ψ p (u ++ v) → RootDead c ψ p u := by
  rintro ⟨z, hz⟩
  exact ⟨v ++ z, by simpa [List.append_assoc] using hz⟩

/-- Condition (U) holds if and only if no root-dead visible seed in `ψ` is live in `φ`. -/
theorem condU_iff : CondU c φ ψ ↔
    ∀ x s u, RootDead c ψ (x, s) u → ¬ Live c φ (x, s, u) := by
  constructor
  · intro h x s u hd hl
    obtain ⟨r, hr, hreach⟩ := (rootDead_iff_reach_forbiddenRoot c ψ (x, s) u).mp hd
    exact h (x, s, u) hl r hr hreach
  · intro h ⟨x, s, u⟩ hl r hr hreach
    exact h x s u ((rootDead_iff_reach_forbiddenRoot c ψ (x, s) u).mpr ⟨r, hr, hreach⟩) hl

/-- If the consequent upper summary after `γ` is nonempty, every proper prefix of `γ` is root-dead
in `ψ`. -/
theorem head_prefix_rootDead {p : X × Bool} {γ : List (Fin n)} {i : ℕ}
    (h : (Automata.P (signedSys c ψ) (.inl p.1, p.2) γ).Nonempty)
    (hi : i < γ.length) : RootDead c ψ p (γ.take i) :=
  ⟨[], by simpa using P_proper_prefix_forbidden h hi⟩

/-- State space of the shared target reader: antecedent upper summary, latched fact-conflict flag,
and consequent upper summary. -/
abbrev TargetState (X Z : Type*) :=
  Finset (X × Bool) × Bool × Finset ((X ⊕ Z) × Bool)

variable (c φ ψ)

/-- Shared target reader for visible seed `p`: tracks the antecedent and consequent upper summaries
together with a Boolean flag latching the first prefix satisfying `MeetsFlippedFacts c φ`. -/
def targetDFA (p : X × Bool) : LDFA (Fin n) (TargetState X Z) where
  start := (Automata.up (signedSys c φ) p,
    decide (MeetsFlippedFacts c φ (Automata.up (signedSys c φ) p)),
    Automata.up (signedSys c ψ) (.inl p.1, p.2))
  step S b :=
    let P := Automata.pstep (signedSys c φ) S.1 b
    (P, S.2.1 || decide (MeetsFlippedFacts c φ P), Automata.pstep (signedSys c ψ) S.2.2 b)

/-- Antecedent unit-deadness predicate on a `TargetState`. -/
def TargetUnitDead (S : TargetState X Z) : Prop :=
  S.2.1 = true ∨ ReachesForbidden c φ S.1 ∨ ReachesFactConflict c φ S.1

/-- Consequent root-deadness predicate on a `TargetState`. -/
def TargetRootDead (S : TargetState X Z) : Prop := ReachesForbidden c ψ S.2.2

/-- `TargetUnitDead` is decidable. -/
instance (S : TargetState X Z) : Decidable (TargetUnitDead c φ S) :=
  inferInstanceAs
    (Decidable (S.2.1 = true ∨ ReachesForbidden c φ S.1 ∨ ReachesFactConflict c φ S.1))

/-- `TargetRootDead` is decidable. -/
instance (S : TargetState X Z) : Decidable (TargetRootDead c ψ S) :=
  inferInstanceAs (Decidable (ReachesForbidden c ψ S.2.2))

/-- Target states avoiding both antecedent unit-deadness and consequent root-deadness. -/
def targetRej : Finset (TargetState X Z) := Finset.univ.filter fun S =>
  ¬ TargetUnitDead c φ S ∧ ¬ TargetRootDead c ψ S

/-- Target states exhibiting consequent root-deadness without antecedent unit-deadness. -/
def targetUnit : Finset (TargetState X Z) := Finset.univ.filter fun S =>
  ¬ TargetUnitDead c φ S ∧ TargetRootDead c ψ S

/-- Pairs of target states whose antecedent upper summaries intersect after a sign flip. -/
def targetSelfAdmit : Finset (TargetState X Z × TargetState X Z) :=
  Finset.univ.filter fun S => (S.1.1 ∩ S.2.1.map flipEmb).Nonempty

variable {c φ ψ}

/-- Running `targetDFA` records both upper summaries and whether any prefix hit
`MeetsFlippedFacts`. -/
theorem targetDFA_run (p : X × Bool) (u : List (Fin n)) :
    ((targetDFA c φ ψ p).run u).1 = Automata.P (signedSys c φ) p u ∧
    (((targetDFA c φ ψ p).run u).2.1 = true ↔
      ∃ e ≤ u.length, MeetsFlippedFacts c φ (Automata.P (signedSys c φ) p (u.take e))) ∧
    ((targetDFA c φ ψ p).run u).2.2 = Automata.P (signedSys c ψ) (.inl p.1, p.2) u := by
  induction u using List.reverseRecOn with
  | nil => simp [targetDFA, LDFA.run_eq_runFrom, LDFA.runFrom]
  | append_singleton u b ih =>
    rw [LDFA.run_snoc]
    change Automata.pstep (signedSys c φ) _ b = _ ∧
      ((_ || decide (MeetsFlippedFacts c φ (Automata.pstep (signedSys c φ) _ b))) = true ↔ _) ∧
      Automata.pstep (signedSys c ψ) _ b = _
    rw [ih.1, ih.2.2, ← Automata.P_snoc, ← Automata.P_snoc]
    refine ⟨rfl, ?_, rfl⟩
    rw [Bool.or_eq_true, decide_eq_true_eq, ih.2.1]
    exact (exists_prefix_snoc
      (fun t => MeetsFlippedFacts c φ (Automata.P (signedSys c φ) p t)) u b).symm

/-- `TargetUnitDead` on the run of `targetDFA` characterizes `UnitDead`. -/
theorem targetDFA_unitDead (p : X × Bool) (u : List (Fin n)) :
    TargetUnitDead c φ ((targetDFA c φ ψ p).run u) ↔ UnitDead c φ p u := by
  rw [TargetUnitDead, (targetDFA_run p u).1, (targetDFA_run p u).2.1, unitDead_iff_state]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

/-- `TargetRootDead` on the run of `targetDFA` characterizes `RootDead`. -/
theorem targetDFA_rootDead (p : X × Bool) (u : List (Fin n)) :
    TargetRootDead c ψ ((targetDFA c φ ψ p).run u) ↔ RootDead c ψ p u := by
  rw [TargetRootDead, (targetDFA_run p u).2.2, rootDead_iff_state]

/-- Membership in `targetRej` means neither `UnitDead` nor `RootDead` holds. -/
theorem targetDFA_rej (p : X × Bool) (u : List (Fin n)) :
    (targetDFA c φ ψ p).run u ∈ targetRej c φ ψ ↔
      ¬ UnitDead c φ p u ∧ ¬ RootDead c ψ p u := by
  simp only [targetRej, Finset.mem_filter, Finset.mem_univ, true_and,
    targetDFA_unitDead, targetDFA_rootDead]

/-- Membership in `targetUnit` means `RootDead` holds without `UnitDead`. -/
theorem targetDFA_unit (p : X × Bool) (u : List (Fin n)) :
    (targetDFA c φ ψ p).run u ∈ targetUnit c φ ψ ↔
      ¬ UnitDead c φ p u ∧ RootDead c ψ p u := by
  simp only [targetUnit, Finset.mem_filter, Finset.mem_univ, true_and,
    targetDFA_unitDead, targetDFA_rootDead]

/-- Membership in `targetSelfAdmit` is opposite-sign intersection of antecedent upper summaries. -/
theorem targetDFA_selfAdmit (p : X × Bool) (u : List (Fin n)) (i j : ℕ) :
    ((targetDFA c φ ψ p).atCut u i, (targetDFA c φ ψ p).atCut u j) ∈
        targetSelfAdmit (X := X) (Z := Z) ↔
      (Automata.P (signedSys c φ) p (u.take i) ∩
        (Automata.P (signedSys c φ) p (u.take j)).map flipEmb).Nonempty := by
  simp only [targetSelfAdmit, Finset.mem_filter, Finset.mem_univ, true_and,
    LDFA.atCut, (targetDFA_run p (u.take i)).1, (targetDFA_run p (u.take j)).1]

/-- Cut states of `targetDFA` record the prefix summaries and earlier fact-conflict hits. -/
theorem targetDFA_atCut (p : X × Bool) (u : List (Fin n)) (j : ℕ) :
    ((targetDFA c φ ψ p).atCut u j).1 = Automata.P (signedSys c φ) p (u.take j) ∧
    (((targetDFA c φ ψ p).atCut u j).2.1 = true ↔
      ∃ e ≤ min j u.length, MeetsFlippedFacts c φ (Automata.P (signedSys c φ) p (u.take e))) ∧
    ((targetDFA c φ ψ p).atCut u j).2.2 =
      Automata.P (signedSys c ψ) (.inl p.1, p.2) (u.take j) := by
  obtain ⟨hp, hf, hq⟩ := targetDFA_run (c := c) (φ := φ) (ψ := ψ) p (u.take j)
  refine ⟨hp, ?_, hq⟩
  rw [LDFA.atCut, hf]
  simp only [List.length_take, List.take_take]
  constructor
  · rintro ⟨e, he, hh⟩
    exact ⟨e, he, by simpa [Nat.min_eq_left (le_trans he (Nat.min_le_left _ _))] using hh⟩
  · rintro ⟨e, he, hh⟩
    exact ⟨e, he, by simpa [Nat.min_eq_left (le_trans he (Nat.min_le_left _ _))] using hh⟩

/-- Target rejection at cut `j` is the absence of both `UnitDead` and `RootDead` on `u.take j`. -/
theorem targetDFA_rej_atCut (p : X × Bool) (u : List (Fin n)) (j : ℕ) :
    (targetDFA c φ ψ p).atCut u j ∈ targetRej c φ ψ ↔
      ¬ UnitDead c φ p (u.take j) ∧ ¬ RootDead c ψ p (u.take j) :=
  targetDFA_rej p (u.take j)

end Visible

end DeciENSSE.Core.Mixed
