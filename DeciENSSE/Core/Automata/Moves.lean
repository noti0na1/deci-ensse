import DeciENSSE.Core.Automata.Powerset

/-! # Move paths and lowest-point factorization

A move path of a covariant pushdown system is a sequence of `Move` steps (`Moves`).
`lowest_point` factors any move path at its lowest stack height, which is a common suffix of the
source and target stacks: the upper automaton consumes the source prefix, and the lower automaton
produces the target prefix.

The summary characterizations describe move paths above a protected common suffix:
`summaries_D` characterizes balanced paths, `summaries_P` prefix-consuming paths, and
`summaries_Q` prefix-producing paths.

## Main declarations

- `Moves`, `Above`: pushdown move paths and paths above a protected suffix.
- `summaries_D`, `summaries_P`, `summaries_Q`: characterization of `D`, `P`, and `Q` via paths
  above a protected suffix.
- `lowest_point`: two-cut characterization of move reachability.
-/

namespace DeciENSSE.Core.Automata

variable {n : ℕ} {V : Type*}

/-- Pushdown move paths: the reflexive-transitive closure of `Move χ`. -/
abbrev Moves (χ : List (Lit n V)) : Config n V → Config n V → Prop :=
  Relation.ReflTransGen (Move χ)

/-- A move path from `a` to `b` that stays above a protected common suffix `σ`: both stacks end
in `σ`, and removing `σ` yields a valid `Moves` derivation. -/
def Above (χ : List (Lit n V)) (σ : List (Fin n)) (a b : Config n V) : Prop :=
  ∃ u v, a.2 = u ++ σ ∧ b.2 = v ++ σ ∧ Moves χ (a.1, u) (b.1, v)

/-- Removing the protected suffix `σ` reduces `Above χ σ` to `Moves χ`. -/
theorem above_iff {χ : List (Lit n V)} {a b : V} {u v σ : List (Fin n)} :
    Above χ σ (a, u ++ σ) (b, v ++ σ) ↔ Moves χ (a, u) (b, v) := by
  constructor
  · rintro ⟨u', v', hu, hv, h⟩
    have hu' : u = u' := List.append_cancel_right hu
    have hv' : v = v' := List.append_cancel_right hv
    simpa [hu', hv'] using h
  · intro h
    exact ⟨u, v, rfl, rfl, h⟩

section Summaries

variable [Fintype V] [DecidableEq V]

/-- Every pair in `D χ` yields a balanced move path leaving any stack word `w` unchanged. -/
theorem D_moves {χ : List (Lit n V)} {a b : V} (h : (a, b) ∈ D χ) (w : List (Fin n)) :
    Moves χ (a, w) (b, w) := by
  have hd := mem_D_iff.mp h
  clear h
  induction hd generalizing w with
  | refl => exact .refl
  | copy h => exact .single (.copy h)
  | trans _ _ ih₁ ih₂ => exact (ih₁ w).trans (ih₂ w)
  | decomp i hl _ hu ih =>
    exact ((Relation.ReflTransGen.single (.push i hl)).trans (ih (i :: w))).tail (.pop i hu)

/-- Upper summaries witness derivations that consume the read prefix `β`. -/
theorem P_moves {χ : List (Lit n V)} {x b : V} {β : List (Fin n)}
    (h : b ∈ P χ x β) (σ : List (Fin n)) : Moves χ (x, β ++ σ) (b, σ) := by
  induction β using List.reverseRecOn generalizing b σ with
  | nil => exact D_moves (mem_up.mp h) σ
  | append_singleton β i ih =>
    rw [P_snoc, mem_pstep] at h
    obtain ⟨r, hr, bs, hl, hd⟩ := h
    simpa [List.append_assoc] using
      ((ih hr (i :: σ)).tail (.pop i hl)).trans (D_moves hd σ)

/-- Lower summaries witness derivations that produce the read prefix `γ`. -/
theorem Q_moves {χ : List (Lit n V)} {y a : V} {γ : List (Fin n)}
    (h : a ∈ Q χ y γ) (σ : List (Fin n)) : Moves χ (a, σ) (y, γ ++ σ) := by
  induction γ using List.reverseRecOn generalizing a σ with
  | nil => exact D_moves (mem_down.mp h) σ
  | append_singleton γ i ih =>
    rw [Q_snoc, mem_qstep] at h
    obtain ⟨r, hr, as, hl, hd⟩ := h
    simpa [List.append_assoc] using
      ((D_moves hd σ).tail (.push i hl)).trans (ih hr (i :: σ))

/-- Moving the target upward along `D χ` preserves membership in a lower summary. -/
theorem Q_target {χ : List (Lit n V)} {y z a : V} {w : List (Fin n)}
    (hyz : (y, z) ∈ D χ) (h : a ∈ Q χ y w) : a ∈ Q χ z w := by
  induction w using List.reverseRecOn generalizing a with
  | nil => exact mem_down.mpr (D_trans (mem_down.mp h) hyz)
  | append_singleton w i ih =>
    rw [Q_snoc, mem_qstep] at h ⊢
    obtain ⟨r, hr, as, hl, hd⟩ := h
    exact ⟨r, ih hr, as, hl, hd⟩

/-- A push rule extends membership in a lower summary by prepending the pushed direction. -/
theorem Q_push {χ : List (Lit n V)} {as : Fin n → V} {y a : V} {w : List (Fin n)} (i : Fin n)
    (hl : Lit.fLe as y ∈ χ) (h : a ∈ Q χ (as i) w) :
    a ∈ Q χ y (i :: w) := by
  induction w using List.reverseRecOn generalizing a with
  | nil =>
    exact mem_qstep.mpr ⟨y, mem_down.mpr (D_refl χ y), as, hl, mem_down.mp h⟩
  | append_singleton w j ih =>
    rw [Q_snoc, mem_qstep] at h
    rw [show i :: (w ++ [j]) = (i :: w) ++ [j] from rfl, Q_snoc, mem_qstep]
    obtain ⟨r, hr, bs, hb, hd⟩ := h
    exact ⟨r, ih hr, bs, hb, hd⟩

/-- A pop rule strips the leading direction from a lower summary. -/
theorem Q_pop {χ : List (Lit n V)} {bs : Fin n → V} {y a : V} {w : List (Fin n)} (i : Fin n)
    (hu : Lit.leF y bs ∈ χ) (h : a ∈ Q χ y (i :: w)) :
    a ∈ Q χ (bs i) w := by
  induction w using List.reverseRecOn generalizing a with
  | nil =>
    obtain ⟨r, hr, as, hl, hd⟩ := mem_qstep.mp h
    exact mem_down.mpr (D_trans hd (D_decomp i hl (mem_down.mp hr) hu))
  | append_singleton w j ih =>
    rw [show i :: (w ++ [j]) = (i :: w) ++ [j] from rfl, Q_snoc, mem_qstep] at h
    rw [Q_snoc, mem_qstep]
    obtain ⟨r, hr, as, hl, hd⟩ := h
    exact ⟨r, ih hr, as, hl, hd⟩

/-- Lowest-point decomposition of a move path: a shared suffix `σ` and intermediate variable `v`
connecting the upper summary of `β` with the lower summary of `γ`. -/
def Normal (χ : List (Lit n V)) (x : V) (u : List (Fin n)) (y : V) (v : List (Fin n)) : Prop :=
  ∃ β γ σ r, u = β ++ σ ∧ v = γ ++ σ ∧ r ∈ P χ x β ∧ r ∈ Q χ y γ

/-- Appending one pushdown move preserves the lowest-point decomposition. -/
theorem normal_step {χ : List (Lit n V)} {x y z : V} {u v w : List (Fin n)}
    (h : Normal χ x u y v) (hm : Move χ (y, v) (z, w)) : Normal χ x u z w := by
  obtain ⟨β, γ, σ, r, hu, hv, hp, hq⟩ := h
  cases hm with
  | copy hl => exact ⟨β, γ, σ, r, hu, hv, hp, Q_target (D_copy hl) hq⟩
  | push i hl =>
    exact ⟨β, i :: γ, σ, r, hu, congrArg (List.cons i) hv, hp, Q_push i hl hq⟩
  | @pop r' as w i hl =>
    cases γ with
    | nil =>
      have hs : σ = i :: w := hv.symm
      refine ⟨β ++ [i], [], w, as i, ?_, rfl, ?_, ?_⟩
      · simpa [hs, List.append_assoc] using hu
      · rw [P_snoc, mem_pstep]
        exact ⟨y, P_closed hp (mem_down.mp hq), as, hl, D_refl χ _⟩
      · exact mem_down.mpr (D_refl χ _)
    | cons j γ =>
      obtain ⟨rfl, hw⟩ := List.cons.inj hv
      exact ⟨β, γ, σ, r, hu, hw, hp, Q_pop i hl hq⟩

/-- Every move path admits a lowest-point decomposition. -/
theorem moves_normal {χ : List (Lit n V)} {a b : Config n V} (h : Moves χ a b) :
    Normal χ a.1 a.2 b.1 b.2 := by
  induction h with
  | refl =>
    exact ⟨[], [], a.2, a.1, rfl, rfl, mem_up.mpr (D_refl χ _), mem_down.mpr (D_refl χ _)⟩
  | tail _ hm ih => exact normal_step ih hm

/-- Every lowest-point decomposition yields a move path. -/
theorem normal_moves {χ : List (Lit n V)} {x y : V} {u v : List (Fin n)}
    (h : Normal χ x u y v) : Moves χ (x, u) (y, v) := by
  obtain ⟨β, γ, σ, r, rfl, rfl, hp, hq⟩ := h
  exact (P_moves hp σ).trans (Q_moves hq σ)

/-- `D χ` characterizes balanced move paths above any protected suffix `w`. -/
theorem summaries_D {χ : List (Lit n V)} {a b : V} (w : List (Fin n)) :
    (a, b) ∈ D χ ↔ Above χ w (a, w) (b, w) := by
  rw [show Above χ w (a, w) (b, w) = Above χ w (a, [] ++ w) (b, [] ++ w) from rfl, above_iff]
  constructor
  · intro h
    exact D_moves h []
  · intro h
    obtain ⟨β, γ, σ, r, hβ, hγ, hp, hq⟩ := moves_normal h
    have hb : β = [] ∧ σ = [] := List.append_eq_nil_iff.mp hβ.symm
    have hg : γ = [] := (List.append_eq_nil_iff.mp hγ.symm).1
    simp only [hb.1, hg, P_nil, Q_nil, mem_up, mem_down] at hp hq
    exact D_trans hp hq

/-- Upper summaries `P χ` characterize prefix-consuming move paths above a protected suffix. -/
theorem summaries_P {χ : List (Lit n V)} {x b : V} (β σ : List (Fin n)) :
    b ∈ P χ x β ↔ Above χ σ (x, β ++ σ) (b, σ) := by
  rw [show Above χ σ (x, β ++ σ) (b, σ) = Above χ σ (x, β ++ σ) (b, [] ++ σ) from rfl, above_iff]
  constructor
  · intro h
    simpa using P_moves h []
  · intro h
    obtain ⟨β', γ, σ', r, he, hz, hp, hq⟩ := moves_normal h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hz.symm
    simp only [List.append_nil] at he
    subst β'
    exact P_closed hp (mem_down.mp hq)

/-- Lower summaries `Q χ` characterize prefix-producing move paths above a protected suffix. -/
theorem summaries_Q {χ : List (Lit n V)} {y a : V} (γ σ : List (Fin n)) :
    a ∈ Q χ y γ ↔ Above χ σ (a, σ) (y, γ ++ σ) := by
  rw [show Above χ σ (a, σ) (y, γ ++ σ) = Above χ σ (a, [] ++ σ) (y, γ ++ σ) from rfl, above_iff]
  constructor
  · intro h
    simpa using Q_moves h []
  · intro h
    obtain ⟨β, γ', σ', r, hz, he, hp, hq⟩ := moves_normal h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hz.symm
    simp only [List.append_nil] at he
    subst γ'
    exact Q_closed hq (mem_up.mp hp)

/-- Two-cut characterization of move reachability: `Moves χ (x, u) (y, v)` holds if and only if
some pair of cuts with equal remaining suffixes has intersecting upper and lower summaries. -/
theorem lowest_point {χ : List (Lit n V)} {x y : V} {u v : List (Fin n)} :
    Moves χ (x, u) (y, v) ↔ ∃ s ≤ u.length, ∃ e ≤ v.length,
      u.drop s = v.drop e ∧
      (P χ x (u.take s) ∩ Q χ y (v.take e)).Nonempty := by
  constructor
  · intro h
    obtain ⟨β, γ, σ, r, rfl, rfl, hp, hq⟩ := moves_normal h
    refine ⟨β.length, by simp, γ.length, by simp, by simp, ?_⟩
    exact ⟨r, by simpa using Finset.mem_inter.mpr ⟨hp, hq⟩⟩
  · rintro ⟨s, _, e, _, he, r, hr⟩
    apply normal_moves
    exact ⟨u.take s, v.take e, u.drop s, r, (List.take_append_drop s u).symm,
      he ▸ (List.take_append_drop e v).symm, (Finset.mem_inter.mp hr).1, (Finset.mem_inter.mp hr).2⟩

end Summaries

end DeciENSSE.Core.Automata
