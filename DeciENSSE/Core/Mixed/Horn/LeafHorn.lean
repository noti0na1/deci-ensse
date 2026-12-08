import DeciENSSE.Core.Mixed.Horn.Leaf

/-! # Leaf Horn presentation and the least extension

Leaf atoms `(v, s, w)` record membership of path `w` in the signed leaf cone `leaf c (ρ v) s`.
Variable inequalities induce copy moves, constructor literals induce push and pop moves,
extreme-label equations supply facts (root atoms present in every solution), and constructor bounds
supply forbidden roots (root atoms excluded from every solution). Closing the facts and visible
seeds under all moves and right extensions constructs the least candidate extension
(`extends_iff_hull`).

## Main declarations

- `Config`, `configSet`: leaf atoms and the atom set of an assignment.
- `Move`, `Clause`, `Fact`, `ForbiddenRoot`, `OppositeSigns`: the Horn clauses on leaf atoms.
- `IsSolution`, `sat_iff_isSolution`, `isSolution_iff_assignment`: correspondence between Horn
  solutions and satisfying tree assignments.
- `Reach`, `hull`, `hull_least`, `exists_isSolution_superset_iff`: clause derivations and least
  closures.
- `projected`, `projected_iff_hull`, `extends_iff_hull`: existential projection and extension of
  visible assignments.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ}

/-- A leaf atom: a variable, a sign (`false` for `⊤`-cone, `true` for `⊥`-cone), and a path. -/
abbrev Config (n : ℕ) (V : Type*) := V × Bool × List (Fin n)

/-- The set of leaf atoms satisfied by a tree assignment `ρ`. -/
def configSet {V : Type*} (c : Fin n → Bool) (ρ : V → Tree n) : Set (Config n V) :=
  {p | p.2.2 ∈ leaf c (ρ p.1) p.2.1}

/-- One-step literal implications on leaf atoms: copy, push, and pop moves incorporating child
variances into the sign. -/
inductive Move {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V)) :
    Config n V → Config n V → Prop
  /-- Positive copy from `u ≤ v`: `(u, +, w) ⊢ (v, +, w)`. -/
  | copyPlus {u v w} : LitT.le u v ∈ χ → Move c χ (u, false, w) (v, false, w)
  /-- Negative copy from `u ≤ v`: `(v, -, w) ⊢ (u, -, w)`. -/
  | copyMinus {u v w} : LitT.le u v ∈ χ → Move c χ (v, true, w) (u, true, w)
  /-- Push from `f(a) ≤ u`: `(a i, c i, w) ⊢ (u, +, i :: w)`. -/
  | fLePush {a u w} (i : Fin n) : LitT.fLe a u ∈ χ →
      Move c χ (a i, c i, w) (u, false, i :: w)
  /-- Pop from `f(a) ≤ u`: `(u, -, i :: w) ⊢ (a i, !c i, w)`. -/
  | fLePop {a u w} (i : Fin n) : LitT.fLe a u ∈ χ →
      Move c χ (u, true, i :: w) (a i, !(c i), w)
  /-- Pop from `u ≤ f(a)`: `(u, +, i :: w) ⊢ (a i, c i, w)`. -/
  | leFPop {u a w} (i : Fin n) : LitT.leF u a ∈ χ →
      Move c χ (u, false, i :: w) (a i, c i, w)
  /-- Push from `u ≤ f(a)`: `(a i, !c i, w) ⊢ (u, -, i :: w)`. -/
  | leFPush {u a w} (i : Fin n) : LitT.leF u a ∈ χ →
      Move c χ (a i, !(c i), w) (u, true, i :: w)

/-- Horn clauses: literal moves together with one-letter right extensions. -/
inductive Clause {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V)) :
    Config n V → Config n V → Prop
  /-- A literal move. -/
  | move {p q} : Move c χ p q → Clause c χ p q
  /-- Right extension of a path by one child index. -/
  | extend (v : V) (s : Bool) (w : List (Fin n)) (i : Fin n) :
      Clause c χ (v, s, w) (v, s, w ++ [i])

/-- Facts: root atoms forced into every solution by `v = ⊥` or `v = ⊤`. -/
inductive Fact {V : Type*} (χ : List (LitT n V)) : Config n V → Prop
  /-- `v = ⊥` forces `(v, -, [])`. -/
  | bot {v} : LitT.eqBot v ∈ χ → Fact χ (v, true, [])
  /-- `v = ⊤` forces `(v, +, [])`. -/
  | top {v} : LitT.eqTop v ∈ χ → Fact χ (v, false, [])

/-- Forbidden roots: root atoms excluded from every solution by constructor bounds. -/
inductive ForbiddenRoot {V : Type*} (χ : List (LitT n V)) : Config n V → Prop
  /-- `f(a) ≤ u` forbids `(u, -, [])`. -/
  | fLe {a u} : LitT.fLe a u ∈ χ → ForbiddenRoot χ (u, true, [])
  /-- `u ≤ f(a)` forbids `(u, +, [])`. -/
  | leF {u a} : LitT.leF u a ∈ χ → ForbiddenRoot χ (u, false, [])

/-- Opposite leaf atoms for the same variable and path, independent of `χ`. -/
inductive OppositeSigns {V : Type*} : Config n V → Config n V → Prop
  | pair (v : V) (w : List (Fin n)) : OppositeSigns (v, false, w) (v, true, w)

/-- Closure of a set of leaf atoms under all clauses of `χ`. -/
def Closed {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V))
    (S : Set (Config n V)) : Prop := ∀ ⦃p q⦄, Clause c χ p q → p ∈ S → q ∈ S

/-- Absence of forbidden roots from a set of leaf atoms. -/
def Avoids {V : Type*} (χ : List (LitT n V)) (S : Set (Config n V)) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ¬ ForbiddenRoot χ p

/-- Consistency: no pair of opposite leaf atoms belongs to the set. -/
def Consistent {V : Type*} (S : Set (Config n V)) : Prop :=
  ∀ ⦃p q⦄, OppositeSigns p q → p ∈ S → q ∈ S → False

/-- A Horn solution: a set of leaf atoms closed under all clauses, containing all facts, avoiding
all forbidden roots, and containing no pair of opposite atoms. -/
structure IsSolution {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V))
    (S : Set (Config n V)) : Prop where
  closed : Closed c χ S
  facts : ∀ ⦃p⦄, Fact χ p → p ∈ S
  avoids : Avoids χ S
  consistent : Consistent S

variable {V : Type*} {c : Fin n → Bool} {χ : List (LitT n V)}

/-- The leaf atom set of every tree assignment is consistent. -/
theorem configSet_consistent (ρ : V → Tree n) : Consistent (configSet c ρ) := by
  intro p q h hp hq
  cases h with
  | pair v w => exact leaf_disjoint c (ρ v) w hp hq

/-- An assignment satisfies `χ` if and only if its leaf atom set is a Horn solution. -/
theorem sat_iff_isSolution (ρ : V → Tree n) : SatT c ρ χ ↔ IsSolution c χ (configSet c ρ) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, configSet_consistent ρ⟩
    · intro p q hpq hp
      cases hpq with
      | extend v s w i => exact leaf_extension c (ρ v) s w [i] hp
      | move hm =>
        cases hm with
        | copyPlus hl => exact ((treeLe_iff_leaf _ _ _).mp (h _ hl)).1 hp
        | copyMinus hl => exact ((treeLe_iff_leaf _ _ _).mp (h _ hl)).2 hp
        | fLePush i hl => exact ((node_treeLe_iff_leaf _ _ _).mp (h _ hl)).1 i _ hp
        | fLePop i hl => exact ((node_treeLe_iff_leaf _ _ _).mp (h _ hl)).2.1 i _ hp
        | leFPop i hl => exact ((treeLe_node_iff_leaf _ _ _).mp (h _ hl)).1 i _ hp
        | leFPush i hl => exact ((treeLe_node_iff_leaf _ _ _).mp (h _ hl)).2.1 i _ hp
    · intro p hp
      cases hp with
      | bot hl => exact (leaf_root_bot c _).mpr (h _ hl)
      | top hl => exact (leaf_root_top c _).mpr (h _ hl)
    · intro p hp hr
      cases hr with
      | fLe hl => exact ((node_treeLe_iff_leaf _ _ _).mp (h _ hl)).2.2 hp
      | leF hl => exact ((treeLe_node_iff_leaf _ _ _).mp (h _ hl)).2.2 hp
  · intro h l hl
    cases l with
    | le u v =>
      exact (treeLe_iff_leaf _ _ _).mpr
        ⟨fun _ hw => h.closed (.move (.copyPlus hl)) hw,
          fun _ hw => h.closed (.move (.copyMinus hl)) hw⟩
    | fLe a u =>
      exact (node_treeLe_iff_leaf _ _ _).mpr
        ⟨fun i _ hw => h.closed (.move (.fLePush i hl)) hw,
          fun i _ hw => h.closed (.move (.fLePop i hl)) hw, fun hw => h.avoids hw (.fLe hl)⟩
    | leF u a =>
      exact (treeLe_node_iff_leaf _ _ _).mpr
        ⟨fun i _ hw => h.closed (.move (.leFPop i hl)) hw,
          fun i _ hw => h.closed (.move (.leFPush i hl)) hw, fun hw => h.avoids hw (.leF hl)⟩
    | eqBot u => exact (leaf_root_bot c _).mp (h.facts (.bot hl))
    | eqTop u => exact (leaf_root_top c _).mp (h.facts (.top hl))

/-- Clause closure implies closure under arbitrary right extensions. -/
theorem Closed.extension {S : Set (Config n V)} (h : Closed c χ S)
    (v : V) (s : Bool) : ExtensionClosed {w | (v, s, w) ∈ S} := by
  intro u w hu
  induction w using List.reverseRecOn with
  | nil => simpa using hu
  | append_singleton w i ih =>
    simpa [List.append_assoc] using h (.extend v s (u ++ w) i) ih

/-- Decode a closed, consistent set of leaf atoms into a tree assignment. -/
noncomputable def assignmentOf (S : Set (Config n V)) (hc : Closed c χ S)
    (hd : Consistent S) : V → Tree n := fun v =>
  decode c ⟨fun s => {w | (v, s, w) ∈ S}, hc.extension v,
    fun w hp hm => hd (.pair v w) hp hm⟩

/-- Decoding recovers precisely the given set of leaf atoms. -/
@[simp] theorem configSet_assignmentOf (S : Set (Config n V))
    (hc : Closed c χ S) (hd : Consistent S) :
    configSet c (assignmentOf S hc hd) = S := by
  ext ⟨v, s, w⟩
  exact Set.ext_iff.mp (leaf_decode c _ s) w

/-- Leaf atom sets uniquely determine tree assignments. -/
theorem configSet_injective : Function.Injective (configSet (V := V) c) := by
  intro ρ τ he
  funext v
  apply leaf_injective c
  intro s
  ext w
  exact Set.ext_iff.mp he (v, s, w)

/-- Horn solutions are precisely the leaf atom sets of satisfying assignments. -/
theorem isSolution_iff_assignment {S : Set (Config n V)} :
    IsSolution c χ S ↔ ∃ ρ, SatT c ρ χ ∧ configSet c ρ = S := by
  constructor
  · intro h
    refine ⟨assignmentOf S h.closed h.consistent, ?_, configSet_assignmentOf ..⟩
    apply (sat_iff_isSolution _).mpr
    simpa using h
  · rintro ⟨ρ, h, rfl⟩
    exact (sat_iff_isSolution ρ).mp h

/-! ## Derivations and least closures -/

/-- Finite clause derivations: the reflexive-transitive closure of `Clause c χ`. -/
abbrev Reach (c : Fin n → Bool) (χ : List (LitT n V)) : Config n V → Config n V → Prop :=
  Relation.ReflTransGen (Clause c χ)

/-- Append one clause step to a derivation. -/
theorem Reach.step {a b d : Config n V} (h : Reach c χ a b) (hs : Clause c χ b d) :
    Reach c χ a d :=
  Relation.ReflTransGen.tail h hs

/-- Least closure of the facts of `χ` together with a seed set `A`. -/
def hull (c : Fin n → Bool) (χ : List (LitT n V)) (A : Set (Config n V)) : Set (Config n V) :=
  {b | ∃ a, (Fact χ a ∨ a ∈ A) ∧ Reach c χ a b}

/-- Clause derivations preserve membership in any closed set. -/
theorem Reach.mem_of_closed {a b : Config n V} {S : Set (Config n V)}
    (h : Reach c χ a b) (hc : Closed c χ S) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact hc hs ih

/-- The hull is closed under all clauses. -/
theorem hull_closed (A : Set (Config n V)) : Closed c χ (hull c χ A) := by
  rintro a b h ⟨s, hs, hr⟩
  exact ⟨s, hs, .step hr h⟩

/-- The hull contains every fact of `χ`. -/
theorem hull_facts (A : Set (Config n V)) {p : Config n V} (hp : Fact χ p) :
    p ∈ hull c χ A := ⟨p, Or.inl hp, .refl⟩

/-- Every seed belongs to its hull. -/
theorem subset_hull (A : Set (Config n V)) : A ⊆ hull c χ A :=
  fun p hp => ⟨p, Or.inr hp, .refl⟩

/-- The hull is the least closed set containing all facts and all seeds in `A`. -/
theorem hull_least {A S : Set (Config n V)} (hc : Closed c χ S)
    (hf : ∀ ⦃p⦄, Fact χ p → p ∈ S) (ha : A ⊆ S) : hull c χ A ⊆ S := by
  rintro b ⟨a, hf' | ha', hr⟩
  · exact hr.mem_of_closed hc (hf hf')
  · exact hr.mem_of_closed hc (ha ha')

/-- Some solution of `χ` contains `A` if and only if `hull c χ A` avoids all forbidden roots and
is consistent. -/
theorem exists_isSolution_superset_iff (A : Set (Config n V)) :
    (∃ S, IsSolution c χ S ∧ A ⊆ S) ↔ Avoids χ (hull c χ A) ∧ Consistent (hull c χ A) := by
  constructor
  · rintro ⟨S, hS, hA⟩
    have hsub := hull_least hS.closed hS.facts hA
    exact ⟨fun {_} hp => hS.avoids (hsub hp),
      fun {_ _} h hp hq => hS.consistent h (hsub hp) (hsub hq)⟩
  · rintro ⟨hn, hd⟩
    exact ⟨hull c χ A, ⟨hull_closed _, (fun {_} => hull_facts _), hn, hd⟩, subset_hull _⟩

/-! ## Visible projection and existential extension -/

variable {X Z : Type*}

/-- Embed a visible leaf atom into the combined variable space `X ⊕ Z`. -/
def visible (a : Config n X) : Config n (X ⊕ Z) := (.inl a.1, a.2)

/-- Restrict a combined atom set to visible variables. -/
def restrict (S : Set (Config n (X ⊕ Z))) : Set (Config n X) := {a | visible a ∈ S}

/-- Visible atom sets that extend to a Horn solution of `ψ`. -/
def projected (c : Fin n → Bool) (ψ : List (LitT n (X ⊕ Z))) : Set (Set (Config n X)) :=
  {S | ∃ T, IsSolution c ψ T ∧ restrict T = S}

/-- Membership of `configSet c ρ` in `projected c ψ` is equivalent to existence of a hidden
extension satisfying `ψ`. -/
theorem projected_configSet (ρ : X → Tree n) (ψ : List (LitT n (X ⊕ Z))) :
    configSet c ρ ∈ projected c ψ ↔ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
  constructor
  · rintro ⟨T, ht, he⟩
    obtain ⟨τ, hτ, rfl⟩ := isSolution_iff_assignment.mp ht
    have hv : (fun x => τ (.inl x)) = ρ := configSet_injective he
    refine ⟨fun z => τ (.inr z), ?_⟩
    have he' : Sum.elim ρ (fun z => τ (.inr z)) = τ := by
      funext v
      cases v with
      | inl x => exact (congrFun hv x).symm
      | inr z => rfl
    rwa [he']
  · rintro ⟨σ, hσ⟩
    exact ⟨configSet c (Sum.elim ρ σ), (sat_iff_isSolution _).mp hσ, rfl⟩

/-- Existential entailment is inclusion of Horn solutions of `φ` into `projected c ψ`. -/
theorem existsEntails_iff_isSolution_subset (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsT c φ ψ ↔ ∀ S, IsSolution c φ S → S ∈ projected c ψ := by
  constructor
  · intro h S hs
    obtain ⟨ρ, hρ, rfl⟩ := isSolution_iff_assignment.mp hs
    obtain ⟨σ, _, hσ⟩ := h ρ (fun _ => trivial) hρ
    exact (projected_configSet ρ ψ).mpr ⟨σ, hσ⟩
  · intro h ρ _ hρ
    obtain ⟨σ, hσ⟩ := (projected_configSet ρ ψ).mp (h _ ((sat_iff_isSolution _).mp hρ))
    exact ⟨σ, fun _ => trivial, hσ⟩

/-- Visible leaf atoms of `ρ` embedded into the combined variable space `X ⊕ Z`. -/
def visibleSeeds (c : Fin n → Bool) (ρ : X → Tree n) : Set (Config n (X ⊕ Z)) :=
  visible '' configSet c ρ

/-- A visible atom set `S` extends to a solution of `ψ` if and only if `hull c ψ (visible '' S)`
avoids all forbidden roots, is consistent, and restricts back to `S`. -/
theorem projected_iff_hull (S : Set (Config n X)) (ψ : List (LitT n (X ⊕ Z))) :
    S ∈ projected c ψ ↔
      Avoids ψ (hull c ψ (visible '' S)) ∧ Consistent (hull c ψ (visible '' S)) ∧
        restrict (hull c ψ (visible '' S)) = S := by
  constructor
  · rintro ⟨T, ht, rfl⟩
    have hh := hull_least ht.closed ht.facts (show visible '' restrict T ⊆ T by
      rintro _ ⟨a, ha, rfl⟩
      exact ha)
    refine ⟨fun {_} hp => ht.avoids (hh hp),
      fun {_ _} h hp hq => ht.consistent h (hh hp) (hh hq), ?_⟩
    exact Set.Subset.antisymm (fun a ha => hh ha) (fun a ha => subset_hull _ ⟨a, ha, rfl⟩)
  · rintro ⟨hn, hd, hv⟩
    exact ⟨_, ⟨hull_closed _, (fun {_} => hull_facts _), hn, hd⟩, hv⟩

/-- A visible assignment `ρ` extends to a solution of `ψ` if and only if the hull of its visible
seeds avoids all forbidden roots, is consistent, and derives no new visible leaf atom. -/
theorem extends_iff_hull (ρ : X → Tree n) (ψ : List (LitT n (X ⊕ Z))) :
    (∃ σ, SatT c (Sum.elim ρ σ) ψ) ↔
      Avoids ψ (hull c ψ (visibleSeeds c ρ)) ∧
      Consistent (hull c ψ (visibleSeeds c ρ)) ∧
      restrict (hull c ψ (visibleSeeds c ρ)) ⊆ configSet c ρ := by
  rw [← projected_configSet, projected_iff_hull]
  have hsub : configSet c ρ ⊆ restrict (hull c ψ (visibleSeeds c ρ)) :=
    fun a ha => subset_hull _ ⟨a, ha, rfl⟩
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.le, fun h => h.antisymm hsub⟩

end DeciENSSE.Core.Mixed
