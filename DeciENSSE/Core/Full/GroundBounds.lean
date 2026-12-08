import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Full.RankedExtension

/-! # Compiling ground bounds into flat literals

A ground bound `g ≤ x` (`lower = true`) or `x ≤ g` (`lower = false`), where `g` is a finite tree,
compiles into one-sided flat literals (`GroundCompiler.compile`): each proper subtree occurrence
of `g` receives a fresh variable, and every generated constructor literal points in the direction
of the bound. Every solution of the compiled literals satisfies the ground bound (`sound`), and
every assignment satisfying the bound extends by placing each subtree at its occurrence variable
(`complete`). Because the children of each generated constructor literal are fresh variables of
strictly greater occurrence depth, appending the compiled literals to `Γ` forms a ranked
extension (`extension`) and therefore introduces no cycle clash.

## Main declarations

- `Occurrence`, `compile`: proper subtree occurrences and ground-bound compilation.
- `sound`, `complete`: soundness and completeness of compilation.
- `extension`: compiling a ground bound produces a `Ranked.Extension`.
-/

namespace DeciENSSE.Core.Full.GroundCompiler

variable {n k : ℕ} {V : Type*}

/-- Proper subtree occurrences of an inductive finite tree. -/
abbrev Occurrence : FTree n → Type
  | .bot | .top => Empty
  | .node a => Σ i : Fin n, Option (Occurrence (a i))

/-- A finite tree has finitely many proper subtree occurrences. -/
instance instFintypeOccurrence : (g : FTree n) → Fintype (Occurrence g)
  | .bot | .top => inferInstanceAs (Fintype Empty)
  | .node a =>
    letI (i : Fin n) : Fintype (Occurrence (a i)) := instFintypeOccurrence (a i)
    inferInstanceAs (Fintype (Σ i : Fin n, Option (Occurrence (a i))))

/-- Depth (at least `1`) of a proper subtree occurrence. -/
def depth : (g : FTree n) → Occurrence g → ℕ
  | .bot, o | .top, o => o.elim
  | .node _, ⟨_, none⟩ => 1
  | .node a, ⟨i, some o⟩ => depth (a i) o + 1

/-- Subtree located at a proper occurrence. -/
def value : (g : FTree n) → Occurrence g → FTree n
  | .bot, o | .top, o => o.elim
  | .node a, ⟨i, none⟩ => a i
  | .node a, ⟨i, some o⟩ => value (a i) o

/-- Flat literals expressing `g ≤ x` (`lower = true`) or `x ≤ g` (`lower = false`), using `e`
to name the proper subtree occurrences of `g`. Generates a one-sided constructor literal at each
constructor node and a leaf equation at each nontrivial leaf (`⊤` for a lower bound, `⊥` for an
upper bound). -/
def compile (lower : Bool) (x : V) :
    (g : FTree n) → (Occurrence g → V) → List (LitT n V)
  | .bot, _ => if lower then [] else [.eqBot x]
  | .top, _ => if lower then [.eqTop x] else []
  | .node a, e =>
    (if lower then .fLe (fun i => e ⟨i, none⟩) x else .leF x (fun i => e ⟨i, none⟩)) ::
      (List.finRange n).flatMap fun i =>
        compile lower (e ⟨i, none⟩) (a i) (fun o => e ⟨i, some o⟩)

/-- Every covariant solution of the compiled literals satisfies the ground bound. -/
theorem sound (lower : Bool) (g : FTree n) (x : V) (e : Occurrence g → V)
    {ρ : V → Tree n} (h : Covariant.Sat ρ (compile lower x g e)) :
    if lower then g.toTree ≤ ρ x else ρ x ≤ g.toTree := by
  induction g generalizing x with
  | bot | top => cases lower <;> simp_all [compile, Covariant.Sat, Covariant.Holds]
  | node a ih =>
    rw [compile, sat_cons] at h
    have hc (i : Fin n) :
        Covariant.Sat ρ (compile lower (e ⟨i, none⟩) (a i) (fun o => e ⟨i, some o⟩)) :=
      fun l hl => h.2 l (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hl⟩)
    cases lower with
    | false =>
      exact le_trans h.1 ((Tree.node_le_node_iff _ _).mpr fun i => ih i _ _ (hc i))
    | true =>
      exact le_trans ((Tree.node_le_node_iff _ _).mpr fun i => ih i _ _ (hc i)) h.1

/-- Any assignment satisfying the ground bound and assigning each occurrence variable its subtree
satisfies the compiled literals. -/
theorem sat_values (lower : Bool) (g : FTree n) (x : V) (e : Occurrence g → V)
    (ρ : V → Tree n) (he : ∀ o, ρ (e o) = (value g o).toTree)
    (h : if lower then g.toTree ≤ ρ x else ρ x ≤ g.toTree) :
    Covariant.Sat ρ (compile lower x g e) := by
  induction g generalizing x with
  | bot | top => cases lower <;> simp_all [compile, Covariant.Sat, Covariant.Holds]
  | node a ih =>
    rw [compile, sat_cons]
    refine ⟨?_, ?_⟩
    · have ha : (fun i => ρ (e ⟨i, none⟩)) = fun i => (a i).toTree :=
        funext fun i => he ⟨i, none⟩
      cases lower <;> simpa [Covariant.Holds, Function.comp_def, ha] using h
    · intro l hl
      obtain ⟨i, _, hl⟩ := List.mem_flatMap.mp hl
      apply ih i _ _ (fun o => he ⟨i, some o⟩) _ l hl
      rw [he ⟨i, none⟩]
      cases lower <;> exact le_rfl

/-- Structural invariant on compiled literals: constructor literals match the bound's direction
with children in `Fresh` of strictly greater rank than the bounded variable, and no variable
inequalities are produced. -/
def IsRankedLiteral (lower : Bool) (Fresh : V → Prop) (rank : V → ℕ) : LitT n V → Prop
  | .fLe a x => lower = true ∧ (∀ i, Fresh (a i) ∧ rank x < rank (a i))
  | .leF x a => lower = false ∧ (∀ i, Fresh (a i) ∧ rank x < rank (a i))
  | .le _ _ => False
  | .eqBot _ | .eqTop _ => True

/-- Every compiled literal satisfies `IsRankedLiteral` when occurrence variables lie in `Fresh`
with rank equal to `rank x + depth g o`. -/
theorem isRankedLiteral_compile (lower : Bool) (g : FTree n) (x : V)
    (e : Occurrence g → V) (Fresh : V → Prop) (rank : V → ℕ)
    (hf : ∀ o, Fresh (e o)) (hr : ∀ o, rank (e o) = rank x + depth g o) :
    ∀ l ∈ compile lower x g e, IsRankedLiteral lower Fresh rank l := by
  induction g generalizing x with
  | bot | top => cases lower <;> simp [compile, IsRankedLiteral]
  | node a ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · have hi (i : Fin n) : Fresh (e ⟨i, none⟩) ∧ rank x < rank (e ⟨i, none⟩) := by
        refine ⟨hf _, ?_⟩
        rw [hr ⟨i, none⟩]
        simp [depth]
      cases lower <;> exact ⟨rfl, hi⟩
    · obtain ⟨i, _, hl⟩ := List.mem_flatMap.mp hl
      apply ih i _ _ (fun o => hf ⟨i, some o⟩) _ l hl
      intro o
      rw [hr ⟨i, some o⟩, hr ⟨i, none⟩]
      simp [depth, Nat.add_assoc, Nat.add_comm]

/-- Fresh variable index assigned to each proper occurrence of `g`, placed after `Fin k`. -/
noncomputable def occurrenceVar (g : FTree n) :
    Occurrence g → Fin (k + Fintype.card (Occurrence g)) :=
  fun o => Fin.natAdd k (Fintype.equivFin (Occurrence g) o)

/-- Extend an assignment `ρ` by assigning each fresh occurrence variable its subtree in `g`. -/
noncomputable def extend (g : FTree n) (ρ : Fin k → Tree n) :
    Fin (k + Fintype.card (Occurrence g)) → Tree n :=
  Fin.addCases ρ (fun i => (value g ((Fintype.equivFin (Occurrence g)).symm i)).toTree)

/-- The extension agrees with `ρ` on the original variables. -/
@[simp] theorem extend_original (g : FTree n) (ρ : Fin k → Tree n) (x : Fin k) :
    extend g ρ (Fin.castAdd _ x) = ρ x := by
  simp [extend]

/-- The extension assigns each occurrence variable its subtree in `g`. -/
@[simp] theorem extend_fresh (g : FTree n) (ρ : Fin k → Tree n) (o : Occurrence g) :
    extend g ρ (occurrenceVar g o) = (value g o).toTree := by
  simp [extend, occurrenceVar]

/-- Every assignment satisfying the ground bound extends to a solution of the compiled
literals. -/
theorem complete (lower : Bool) (g : FTree n) (x : Fin k) (ρ : Fin k → Tree n)
    (h : if lower then g.toTree ≤ ρ x else ρ x ≤ g.toTree) :
    Covariant.Sat (extend g ρ) (compile lower (Fin.castAdd _ x) g (occurrenceVar g)) :=
  sat_values lower g _ _ _ (extend_fresh g ρ) (by simpa using h)

/-- Variable ranking assigning `0` to original variables and occurrence depth to fresh
variables. -/
noncomputable def rank (g : FTree n) : Fin (k + Fintype.card (Occurrence g)) → ℕ :=
  Fin.addCases (fun _ => 0) (fun i => depth g ((Fintype.equivFin (Occurrence g)).symm i))

/-- Appending the compiled literals of a ground bound to `Γ` produces a ranked extension of `Γ`,
with fresh variables serving as sources for a lower bound and as sinks for an upper bound. -/
theorem extension (lower : Bool) (g : FTree n) (x : Fin k) (Γ : List (LitT n (Fin k))) :
    Ranked.Extension Γ (lift Γ _ ++ compile lower (Fin.castAdd _ x) g (occurrenceVar g))
      (fun z => lower = true ∧ k ≤ z.val) (fun z => lower = false ∧ k ≤ z.val)
      (rank g) := by
  let Fresh : Fin (k + Fintype.card (Occurrence g)) → Prop := fun z => k ≤ z.val
  have hf (o : Occurrence g) : Fresh (occurrenceVar g o) := by simp [Fresh, occurrenceVar]
  have hr (o : Occurrence g) : rank (k := k) g (occurrenceVar g o) =
      rank g (Fin.castAdd _ x) + depth g o := by simp [rank, occurrenceVar]
  have hcomp := isRankedLiteral_compile lower g _ _ Fresh (rank g) hf hr
  refine
    { source_not_original := fun hz => by omega
      sink_not_original := fun hz => by omega
      source_not_sink := fun hz ht => by simp_all
      variable_cases := fun z => by
        by_cases hz : z.val < k
        · exact Or.inl ⟨⟨z.val, hz⟩, rfl⟩
        · cases lower <;> simp_all
      original_mem := fun l hl => List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
      copy := fun a b hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact le_mem_lift hz
        · exact False.elim (hcomp _ hz)
      lower := fun a z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact Or.inl (fLe_mem_lift hz)
        · obtain ⟨hd, ha⟩ := hcomp _ hz
          exact Or.inr fun i => ⟨⟨hd, (ha i).1⟩, (ha i).2⟩
      upper := fun z a hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact Or.inl (leF_mem_lift hz)
        · obtain ⟨hd, ha⟩ := hcomp _ hz
          exact Or.inr fun i => ⟨⟨hd, (ha i).1⟩, (ha i).2⟩ }

end DeciENSSE.Core.Full.GroundCompiler
