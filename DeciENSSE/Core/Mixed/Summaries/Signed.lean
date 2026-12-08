import DeciENSSE.Core.Full.Basic
import DeciENSSE.Core.Mixed.Horn.LeafHorn
import DeciENSSE.Core.Automata.Moves

/-! # Covariant automata for signed leaf moves

The signed translation duplicates each variable and switches signs at contravariant children
(`Core.Full.signed`). Dropping extreme-label equations yields the copy, push, and pop rules of a
covariant pushdown system (`signedSys`) whose moves match the pure leaf moves (`moves_iff_signed`),
while facts and forbidden roots remain separate in the leaf Horn presentation. Sign flip reverses
`signedSys`, so lower summaries are flipped upper summaries (`Q_flip`), and every upper summary has
uniform sign (`sign_coherent`).

## Main declarations

- `signedSys`, `configAssoc`, `move_iff_signed`, `moves_iff_signed`: the signed pushdown system.
- `flipV`, `flipEmb`, `D_dual`, `Q_flip`: duality of summaries under sign flip.
- `mem_P_iff_moves`, `lowest_point_leaf`: powerset summaries as pure literal derivations.
- `forbiddenRoot_of_leF_mem_signedSys`, `exists_forbiddenRoot_of_P_snoc_nonempty`,
  `P_append_eq_empty`: pop transitions witness forbidden roots.
- `moves_sign`, `sign_coherent`: sign polarity invariant along pure derivations and summaries.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {V : Type*}

/-- Pushdown rules extracted from the signed translation of a single literal (excluding
extreme-label equations, which are tracked separately as facts and forbidden roots). -/
def signedMovesLit (c : Fin n → Bool) (l : LitT n V) : List (Lit n (V × Bool)) :=
  (Full.signedLit c l).filterMap moveLit

/-- The signed covariant pushdown system associated with a constraint system under variance `c`. -/
def signedSys (c : Fin n → Bool) (χ : List (LitT n V)) : List (Lit n (V × Bool)) :=
  χ.flatMap (signedMovesLit c)

/-- Reassociate leaf atoms `(v, s, w)` as pushdown configurations `((v, s), w)`. -/
def configAssoc : Config n V ≃ Core.Config n (V × Bool) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun p := (p.1.1, p.1.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {c : Fin n → Bool} {χ : List (LitT n V)}

private theorem signed_mem {l : LitT n V} {k : Lit n (V × Bool)}
    (hl : l ∈ χ) (hk : k ∈ signedMovesLit c l) : k ∈ signedSys c χ :=
  List.mem_flatMap.mpr ⟨l, hl, hk⟩

private theorem move_to_signed {p q : Config n V} (h : Move c χ p q) :
    Core.Move (signedSys c χ) (configAssoc p) (configAssoc q) := by
  cases h with
  | copyPlus hl => exact .copy (signed_mem hl (by simp [signedMovesLit, Full.signedLit, moveLit]))
  | copyMinus hl => exact .copy (signed_mem hl (by simp [signedMovesLit, Full.signedLit, moveLit]))
  | @fLePush a u w i hl =>
    exact Core.Move.push (w := w) i (signed_mem (c := c) hl
      (show Lit.fLe (fun j => (a j, c j)) (u, false) ∈
        signedMovesLit c (.fLe a u) by simp [signedMovesLit, Full.signedLit, moveLit]))
  | @fLePop a u w i hl =>
    exact Core.Move.pop (w := w) i (signed_mem (c := c) hl
      (show Lit.leF (u, true) (fun j => (a j, !(c j))) ∈
        signedMovesLit c (.fLe a u) by simp [signedMovesLit, Full.signedLit, moveLit]))
  | @leFPop u a w i hl =>
    exact Core.Move.pop (w := w) i (signed_mem (c := c) hl
      (show Lit.leF (u, false) (fun j => (a j, c j)) ∈
        signedMovesLit c (.leF u a) by simp [signedMovesLit, Full.signedLit, moveLit]))
  | @leFPush u a w i hl =>
    exact Core.Move.push (w := w) i (signed_mem (c := c) hl
      (show Lit.fLe (fun j => (a j, !(c j))) (u, true) ∈
        signedMovesLit c (.leF u a) by simp [signedMovesLit, Full.signedLit, moveLit]))

private theorem signed_to_move {p q : Core.Config n (V × Bool)}
    (h : Core.Move (signedSys c χ) p q) :
    Move c χ (configAssoc.symm p) (configAssoc.symm q) := by
  cases h with
  | copy hl =>
    obtain ⟨l, hsrc, hk⟩ := List.mem_flatMap.mp hl
    cases l <;> simp only [signedMovesLit, Full.signedLit, moveLit, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil,
      or_false, Lit.le.injEq, reduceCtorEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .copyPlus hsrc
    · exact .copyMinus hsrc
  | push i hl =>
    obtain ⟨l, hsrc, hk⟩ := List.mem_flatMap.mp hl
    cases l <;> simp only [signedMovesLit, Full.signedLit, moveLit, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil,
      or_false, false_or, Lit.fLe.injEq, reduceCtorEq] at hk
    all_goals rcases hk with ⟨rfl, rfl⟩
    · exact .fLePush (c := c) i hsrc
    · exact .leFPush (c := c) i hsrc
  | pop i hl =>
    obtain ⟨l, hsrc, hk⟩ := List.mem_flatMap.mp hl
    cases l <;> simp only [signedMovesLit, Full.signedLit, moveLit, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil,
      or_false, false_or, Lit.leF.injEq, reduceCtorEq] at hk
    all_goals rcases hk with ⟨rfl, rfl⟩
    · exact .fLePop _ hsrc
    · exact .leFPop _ hsrc

/-- The signed translation preserves and reflects single literal moves. -/
theorem move_iff_signed {p q : Config n V} :
    Move c χ p q ↔ Core.Move (signedSys c χ) (configAssoc p) (configAssoc q) :=
  ⟨move_to_signed, signed_to_move⟩

/-- The signed translation preserves and reflects pure literal derivations. -/
theorem moves_iff_signed {p q : Config n V} :
    Relation.ReflTransGen (Move c χ) p q ↔
      Automata.Moves (signedSys c χ) (configAssoc p) (configAssoc q) :=
  ⟨fun h => h.lift configAssoc fun _ _ => move_to_signed,
    fun h => h.lift configAssoc.symm fun _ _ => signed_to_move⟩

/-- Flip the sign of a signed variable. -/
def flipV (p : V × Bool) : V × Bool := (p.1, !p.2)

/-- Flipping a signed variable twice is the identity. -/
@[simp] theorem flipV_flipV (p : V × Bool) : flipV (flipV p) = p := by
  simp [flipV]

/-- Sign flip packaged as a `Function.Embedding`. -/
def flipEmb : (V × Bool) ↪ (V × Bool) :=
  ⟨flipV, fun _ _ h => by simpa using congrArg flipV h⟩

/-- `flipEmb` acts by `flipV`. -/
@[simp] theorem flipEmb_apply (p : V × Bool) : flipEmb p = flipV p := rfl

/-- Membership in a sign-flipped finite set is opposite-sign membership. -/
@[simp] theorem mem_map_flip {S : Finset (V × Bool)} {x : V × Bool} :
    x ∈ S.map flipEmb ↔ flipV x ∈ S := by
  simp only [Finset.mem_map, flipEmb_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨flipV x, h, flipV_flipV x⟩

/-- Reverse a covariant rule and flip the signs of its variables. -/
def dualLit : Lit n (V × Bool) → Lit n (V × Bool)
  | .le x y => .le (flipV y) (flipV x)
  | .fLe a u => .leF (flipV u) (fun i => flipV (a i))
  | .leF u a => .fLe (fun i => flipV (a i)) (flipV u)

/-- The signed pushdown system is closed under `dualLit`. -/
theorem signed_dual {l : Lit n (V × Bool)} (h : l ∈ signedSys c χ) :
    dualLit l ∈ signedSys c χ := by
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp h
  apply signed_mem hk
  cases k <;> simp [signedMovesLit, Full.signedLit, moveLit] at hl ⊢
  all_goals rcases hl with rfl | rfl <;> simp [dualLit, flipV]

/-- Every pure literal move preserves `sign ⊕ polarity c path`. -/
theorem move_sign {p q : Config n V} (h : Move c χ p q) :
    Bool.xor q.2.1 (polarity c q.2.2) = Bool.xor p.2.1 (polarity c p.2.2) := by
  cases h <;> simp

/-- Every pure literal derivation preserves `sign ⊕ polarity c path`. -/
theorem moves_sign {p q : Config n V}
    (h : Relation.ReflTransGen (Move c χ) p q) :
    Bool.xor q.2.1 (polarity c q.2.2) = Bool.xor p.2.1 (polarity c p.2.2) := by
  induction h with
  | refl => rfl
  | tail _ hm ih => exact (move_sign hm).trans ih

private theorem deriv_dual {x y : V × Bool}
    (h : Automata.Deriv (signedSys c χ) x y) :
    Automata.Deriv (signedSys c χ) (flipV y) (flipV x) := by
  induction h with
  | refl => exact .refl _
  | copy hl => exact .copy (signed_dual hl)
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | decomp i hl _ hu ih =>
    exact Automata.Deriv.decomp i (signed_dual hu) ih (signed_dual hl)

/-- The left-hand variable of an upper constructor rule in `signedSys c χ` is a forbidden root of
`χ`. -/
theorem forbiddenRoot_of_leF_mem_signedSys {r : V × Bool} {a : Fin n → V × Bool}
    (h : Lit.leF r a ∈ signedSys c χ) : ForbiddenRoot χ (r.1, r.2, []) := by
  obtain ⟨l, hl, hk⟩ := List.mem_flatMap.mp h
  cases l <;> simp only [signedMovesLit, Full.signedLit, moveLit, List.filterMap_cons,
    List.filterMap_nil, List.mem_cons, List.not_mem_nil,
    or_false, false_or, Lit.leF.injEq, reduceCtorEq] at hk
  all_goals rcases hk with ⟨rfl, rfl⟩
  · exact .fLe hl
  · exact .leF hl

/-! ## Powerset summaries of the signed system -/

section Automata

variable [Fintype V] [DecidableEq V]

/-- Sign flip reverses the saturated summary relation `D`. -/
theorem D_dual {x y : V × Bool} :
    (x, y) ∈ Automata.D (signedSys c χ) ↔ (flipV y, flipV x) ∈ Automata.D (signedSys c χ) := by
  constructor
  · exact fun h => Automata.mem_D_iff.mpr (deriv_dual (Automata.mem_D_iff.mp h))
  · intro h
    simpa using Automata.mem_D_iff.mpr (deriv_dual (Automata.mem_D_iff.mp h))

/-- Lower initial summaries are sign-flipped upper initial summaries. -/
theorem down_flip (y : V × Bool) :
    Automata.down (signedSys c χ) (flipV y) = (Automata.up (signedSys c χ) y).map flipEmb := by
  ext x
  simp only [Automata.mem_down, mem_map_flip, Automata.mem_up]
  simpa using (D_dual (x := x) (y := flipV y))

/-- One lower-automaton transition is a sign-flipped upper-automaton transition. -/
theorem qstep_flip (S : Finset (V × Bool)) (i : Fin n) :
    Automata.qstep (signedSys c χ) (S.map flipEmb) i =
      (Automata.pstep (signedSys c χ) S i).map flipEmb := by
  ext x
  simp only [Automata.mem_qstep, mem_map_flip, Automata.mem_pstep]
  constructor
  · rintro ⟨r, hr, a, hl, hd⟩
    exact ⟨flipV r, hr, (fun j => flipV (a j)), signed_dual hl, D_dual.mp hd⟩
  · rintro ⟨r, hr, a, hl, hd⟩
    refine ⟨flipV r, by simpa using hr, (fun j => flipV (a j)), signed_dual hl, ?_⟩
    have hh := D_dual.mp hd
    simpa using hh

/-- Lower-automaton runs are sign-flipped upper-automaton runs. -/
theorem Q_flip (y : V × Bool) (w : List (Fin n)) :
    Automata.Q (signedSys c χ) (flipV y) w = (Automata.P (signedSys c χ) y w).map flipEmb := by
  induction w using List.reverseRecOn with
  | nil => exact down_flip y
  | append_singleton w i ih => rw [Automata.Q_snoc, Automata.P_snoc, ih, qstep_flip]

/-- A signed variable belongs to the upper summary of `β` if and only if some move path pops all of
`β`. -/
theorem mem_P_iff_moves {x r : V × Bool} (β : List (Fin n)) :
    r ∈ Automata.P (signedSys c χ) x β ↔ Automata.Moves (signedSys c χ) (x, β) (r, []) := by
  have h := Automata.summaries_P (χ := signedSys c χ) (x := x) (b := r) β []
  simpa only [List.append_nil] using h.trans (Automata.above_iff (u := β) (v := []) (σ := []))

/-- If an upper summary stays nonempty after reading one more letter `i`, some variable of the
previous summary is a forbidden root. -/
theorem exists_forbiddenRoot_of_P_snoc_nonempty {x : V × Bool} {β : List (Fin n)} {i : Fin n}
    (h : (Automata.P (signedSys c χ) x (β ++ [i])).Nonempty) :
    ∃ r ∈ Automata.P (signedSys c χ) x β, ForbiddenRoot χ (r.1, r.2, []) := by
  obtain ⟨_, ha⟩ := h
  rw [Automata.P_snoc, Automata.mem_pstep] at ha
  obtain ⟨r, hr, _, hl, _⟩ := ha
  exact ⟨r, hr, forbiddenRoot_of_leF_mem_signedSys hl⟩

/-- Once an upper summary becomes empty, it remains empty along every extension. -/
theorem P_append_eq_empty {x : V × Bool} {β : List (Fin n)}
    (h : Automata.P (signedSys c χ) x β = ∅) (γ : List (Fin n)) :
    Automata.P (signedSys c χ) x (β ++ γ) = ∅ := by
  induction γ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton _ i ih => rw [← List.append_assoc, Automata.P_snoc, ih, Automata.pstep_empty]

/-- Lowest-point factorization for pure leaf derivations: an upper summary of a source prefix meets
a lower summary of a target prefix with equal residual suffixes. -/
theorem lowest_point_leaf {p q : V} {s s' : Bool} {u t : List (Fin n)} :
    Relation.ReflTransGen (Move c χ) (p, s, u) (q, s', t) ↔
      ∃ i ≤ u.length, ∃ e ≤ t.length, u.drop i = t.drop e ∧
        (Automata.P (signedSys c χ) (p, s) (u.take i) ∩
          Automata.Q (signedSys c χ) (q, s') (t.take e)).Nonempty := by
  rw [moves_iff_signed]
  exact Automata.lowest_point

/-- Every signed variable in an upper summary shares the same sign `s ⊕ polarity c w`. -/
theorem sign_coherent {p : V} {s : Bool} {r : V × Bool} {w : List (Fin n)}
    (h : r ∈ Automata.P (signedSys c χ) (p, s) w) :
    r.2 = Bool.xor s (polarity c w) := by
  have hh : Relation.ReflTransGen (Move c χ) (p, s, w) (r.1, r.2, []) :=
    moves_iff_signed.mpr ((mem_P_iff_moves w).mp h)
  simpa using moves_sign hh

end Automata

end DeciENSSE.Core.Mixed
