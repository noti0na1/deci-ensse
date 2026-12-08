import DeciENSSE.Core.Mixed.Horn.LeafHorn

/-! # Duality and singleton deadness for leaf Horn presentations

Pure literal moves reverse under sign flip (`moves_dual`), and right-extension steps commute to the
start of any derivation (`reach_iff_moves`). A seed atom is *live* when some solution contains it,
which holds if and only if its singleton closure avoids all forbidden roots and is consistent
(`live_iff`). In a satisfiable system, a seed is dead if and only if it reaches a forbidden root,
the facts force the opposite atom of one of its extensions, or it reaches such an opposite atom
itself (`dead_iff`).

## Main declarations

- `Moves`, `flipC`, `moves_dual`, `moves_append`, `reach_iff_moves`: pure literal derivations.
- `leastClosure`, `seedClosure`, `Live`, `live_iff`, `sat_iff_leastClosure`: fact and singleton
  closures, liveness, and satisfiability.
- `collision_return`, `dead_iff`: reversing colliding derivations and characterizing dead seeds.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ} {V : Type*} {c : Fin n → Bool} {χ : List (LitT n V)}

/-! ## Pure moves and sign-flip duality -/

/-- Pure literal derivations without right-extension steps. -/
abbrev Moves (c : Fin n → Bool) (χ : List (LitT n V)) :=
  Relation.ReflTransGen (Move c χ)

/-- Flip the sign of a leaf atom (passing between the `⊤`- and `⊥`-cones). -/
def flipC (p : Config n V) : Config n V := (p.1, !p.2.1, p.2.2)

/-- Literal moves come in reversed opposite-sign pairs. -/
theorem move_dual {p q : Config n V} (h : Move c χ p q) :
    Move c χ (flipC q) (flipC p) := by
  cases h with
  | copyPlus hl => exact .copyMinus hl
  | copyMinus hl => exact .copyPlus hl
  | fLePush i hl => exact .fLePop i hl
  | fLePop i hl => simpa [flipC] using Move.fLePush (c := c) i hl
  | leFPop i hl => exact .leFPush i hl
  | leFPush i hl => simpa [flipC] using Move.leFPop (c := c) i hl

/-- Reversing a pure derivation flips the sign of every atom along it. -/
theorem moves_dual {p q : Config n V} (h : Moves c χ p q) :
    Moves c χ (flipC q) (flipC p) := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact ih.head (move_dual hm)

/-- A literal move preserves any common right suffix. -/
theorem move_append (σ : List (Fin n)) {p q : Config n V} (h : Move c χ p q) :
    Move c χ (p.1, p.2.1, p.2.2 ++ σ) (q.1, q.2.1, q.2.2 ++ σ) := by
  cases h with
  | copyPlus hl => exact .copyPlus hl
  | copyMinus hl => exact .copyMinus hl
  | fLePush i hl => exact .fLePush i hl
  | fLePop i hl => exact .fLePop i hl
  | leFPop i hl => exact .leFPop i hl
  | leFPush i hl => exact .leFPush i hl

/-- Pure derivations operate only at the head of the path and preserve any right suffix. -/
theorem moves_append (σ : List (Fin n)) {p q : Config n V} (h : Moves c χ p q) :
    Moves c χ (p.1, p.2.1, p.2.2 ++ σ) (q.1, q.2.1, q.2.2 ++ σ) := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact ih.tail (move_append σ hm)

/-- Every pure derivation is a clause derivation. -/
theorem moves_reach {a b : Config n V} (h : Moves c χ a b) : Reach c χ a b :=
  Relation.ReflTransGen.mono (fun _ _ => Clause.move) _ _ h

/-- Any right extension of a leaf atom is reachable by extension clauses. -/
theorem reach_extend (v : V) (s : Bool) (u α : List (Fin n)) :
    Reach c χ (v, s, u) (v, s, u ++ α) := by
  induction α using List.reverseRecOn with
  | nil => simpa using (Relation.ReflTransGen.refl : Reach c χ (v, s, u) (v, s, u))
  | append_singleton α i ih =>
    simpa [List.append_assoc] using ih.tail (.extend v s (u ++ α) i)

/-- Every clause derivation factors as a single right extension followed by pure literal moves. -/
theorem reach_iff_moves {v : V} {s : Bool} {u : List (Fin n)} {b : Config n V} :
    Reach c χ (v, s, u) b ↔ ∃ α, Moves c χ (v, s, u ++ α) b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], by simpa using Relation.ReflTransGen.refl⟩
    | tail _ hs ih =>
      obtain ⟨α, hα⟩ := ih
      cases hs with
      | move hm => exact ⟨α, hα.tail hm⟩
      | extend _ _ _ i =>
        exact ⟨α ++ [i], by simpa [List.append_assoc] using moves_append [i] hα⟩
  · rintro ⟨α, hα⟩
    exact (reach_extend v s u α).trans (moves_reach hα)

/-! ## Closures, liveness, and deadness -/

/-- Least closure of the facts of `χ` alone. -/
def leastClosure (c : Fin n → Bool) (χ : List (LitT n V)) : Set (Config n V) := hull c χ ∅

/-- Least closure of the facts of `χ` together with a single seed atom `a`. -/
def seedClosure (c : Fin n → Bool) (χ : List (LitT n V)) (a : Config n V) : Set (Config n V) :=
  hull c χ {a}

/-- A seed atom is live when some Horn solution of `χ` contains it. -/
def Live (c : Fin n → Bool) (χ : List (LitT n V)) (a : Config n V) : Prop :=
  ∃ S, IsSolution c χ S ∧ a ∈ S

/-- `leastClosure c χ` consists of all atoms reachable from a fact of `χ`. -/
theorem mem_leastClosure {b : Config n V} :
    b ∈ leastClosure c χ ↔ ∃ a, Fact χ a ∧ Reach c χ a b := by
  simp [leastClosure, hull]

/-- `seedClosure c χ a` consists of `leastClosure c χ` together with all atoms reachable from
`a`. -/
theorem mem_seedClosure {a b : Config n V} :
    b ∈ seedClosure c χ a ↔ b ∈ leastClosure c χ ∨ Reach c χ a b := by
  simp [seedClosure, leastClosure, hull, or_and_right, exists_or]

/-- Every Horn solution contains `leastClosure c χ`. -/
theorem leastClosure_subset {S : Set (Config n V)} (hS : IsSolution c χ S) :
    leastClosure c χ ⊆ S :=
  hull_least hS.closed hS.facts (Set.empty_subset _)

/-- Every Horn solution containing `a` contains `seedClosure c χ a`. -/
theorem seedClosure_subset {S : Set (Config n V)} {a : Config n V}
    (hS : IsSolution c χ S) (ha : a ∈ S) : seedClosure c χ a ⊆ S :=
  hull_least hS.closed hS.facts (Set.singleton_subset_iff.mpr ha)

/-- A seed is live if and only if its singleton closure avoids all forbidden roots and is
consistent. -/
theorem live_iff {a : Config n V} :
    Live c χ a ↔ Avoids χ (seedClosure c χ a) ∧ Consistent (seedClosure c χ a) := by
  rw [seedClosure, ← exists_isSolution_superset_iff]
  simp only [Live, Set.singleton_subset_iff]

/-- A system is satisfiable if and only if `leastClosure c χ` avoids all forbidden roots and is
consistent. -/
theorem sat_iff_leastClosure :
    (∃ ρ, SatT c ρ χ) ↔ Avoids χ (leastClosure c χ) ∧ Consistent (leastClosure c χ) := by
  rw [leastClosure, ← exists_isSolution_superset_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, (sat_iff_isSolution ρ).mp hρ, Set.empty_subset _⟩
  · rintro ⟨S, hS, -⟩
    obtain ⟨ρ, hρ, _⟩ := isSolution_iff_assignment.mp hS
    exact ⟨ρ, hρ⟩

/-- Liveness persists under arbitrary right extensions. -/
theorem live_extend {v : V} {s : Bool} {u : List (Fin n)} (α : List (Fin n))
    (h : Live c χ (v, s, u)) : Live c χ (v, s, u ++ α) := by
  obtain ⟨S, hS, ha⟩ := h
  exact ⟨S, hS, (reach_extend v s u α).mem_of_closed hS.closed ha⟩

/-- Right-extending a seed can only shrink its singleton closure. -/
theorem seedClosure_extend_subset (v : V) (s : Bool) (u α : List (Fin n)) :
    seedClosure c χ (v, s, u ++ α) ⊆ seedClosure c χ (v, s, u) :=
  hull_least (hull_closed _) (fun {_} => hull_facts _)
    (Set.singleton_subset_iff.mpr (mem_seedClosure.mpr (Or.inr (reach_extend v s u α))))

/-- Reversing the second of two derivations meeting at opposite atoms yields a derivation from the
first seed to the opposite atom of a right extension of the second seed. -/
theorem collision_return {a : Config n V} {h q : V} {s s' : Bool} {w v : List (Fin n)}
    (h₁ : Reach c χ a (h, s, w)) (h₂ : Reach c χ (q, s', v) (h, !s, w)) :
    ∃ δ, Reach c χ a (q, !s', v ++ δ) := by
  obtain ⟨δ, hd⟩ := reach_iff_moves.mp h₂
  refine ⟨δ, h₁.trans (moves_reach ?_)⟩
  simpa [flipC] using moves_dual hd

/-- A consistent set never contains both signs of a variable at the same path. -/
theorem Consistent.not_flip {S : Set (Config n V)} (hc : Consistent S)
    {v : V} {s : Bool} {w : List (Fin n)} (hp : (v, s, w) ∈ S) : (v, !s, w) ∉ S := by
  intro hm
  cases s with
  | false => exact hc (.pair v w) hp hm
  | true => exact hc (.pair v w) hm hp

/-- In a satisfiable system, a seed is dead if and only if it reaches a forbidden root, the facts
force the opposite atom of one of its extensions, or it reaches such an opposite atom itself. -/
theorem dead_iff (hsat : Avoids χ (leastClosure c χ) ∧ Consistent (leastClosure c χ))
    {p : V} {s : Bool} {u : List (Fin n)} :
    ¬ Live c χ (p, s, u) ↔
      (∃ r, ForbiddenRoot χ r ∧ Reach c χ (p, s, u) r) ∨
      (∃ δ, (p, !s, u ++ δ) ∈ leastClosure c χ) ∨
      (∃ δ, Reach c χ (p, s, u) (p, !s, u ++ δ)) := by
  classical
  constructor
  · intro hdead
    by_cases hn : Avoids χ (seedClosure c χ (p, s, u))
    · have hd : ¬ Consistent (seedClosure c χ (p, s, u)) :=
        fun hd => hdead (live_iff.mpr ⟨hn, hd⟩)
      simp only [Consistent, not_forall] at hd
      obtain ⟨a, b, hab, ha, hb, _⟩ := hd
      cases hab with
      | pair v w =>
        rcases mem_seedClosure.mp ha with hma | hra <;> rcases mem_seedClosure.mp hb with hmb | hrb
        · exact (hsat.2 (.pair v w) hma hmb).elim
        · obtain ⟨f, hf, hfa⟩ := mem_leastClosure.mp hma
          obtain ⟨δ, hδ⟩ := collision_return hfa hrb
          exact Or.inr (Or.inl ⟨δ, mem_leastClosure.mpr ⟨f, hf, hδ⟩⟩)
        · obtain ⟨f, hf, hfb⟩ := mem_leastClosure.mp hmb
          obtain ⟨δ, hδ⟩ := collision_return hfb hra
          exact Or.inr (Or.inl ⟨δ, mem_leastClosure.mpr ⟨f, hf, hδ⟩⟩)
        · exact Or.inr (Or.inr (collision_return hra hrb))
    · simp only [Avoids, not_forall, not_not] at hn
      obtain ⟨r, hrc, hforb⟩ := hn
      rcases mem_seedClosure.mp hrc with hm | hr
      · exact (hsat.1 hm hforb).elim
      · exact Or.inl ⟨r, hforb, hr⟩
  · intro h hlive
    obtain ⟨S, hS, ha⟩ := hlive
    rcases h with ⟨r, hr, hreach⟩ | ⟨δ, hm⟩ | ⟨δ, hr⟩
    · exact hS.avoids (hreach.mem_of_closed hS.closed ha) hr
    · exact hS.consistent.not_flip
        ((reach_extend p s u δ).mem_of_closed hS.closed ha) (leastClosure_subset hS hm)
    · exact hS.consistent.not_flip
        ((reach_extend p s u δ).mem_of_closed hS.closed ha)
        (hr.mem_of_closed hS.closed ha)

end DeciENSSE.Core.Mixed
