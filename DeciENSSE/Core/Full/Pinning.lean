import DeciENSSE.Core.Full.GroundBounds

/-! # Covariant finite-bound pinning

Every finite list of ground bounds satisfied in some covariant solution of a flat system is also
satisfied in a finite covariant solution, provided the system has a finite covariant solution
(`finiteBoundPinning`).

Each bound compiles into one-sided constructor literals over fresh variables
(`GroundCompiler.compile`), forming a ranked extension (`GroundCompiler.extension`) that
preserves finite satisfiability. Adding the bounds inductively proves the result over `Fin k`
(`Pinning.realize_bounds`), which transfers to finite variable types
(`Pinning.finiteBoundPinning_fintype`) and, by restricting to the finitely many occurring
variables, to arbitrary variable types.

## Main declarations

- `Pinning.realize_bounds`: finite realization of ground bounds over `Fin k`.
- `Pinning.finiteBoundPinning_fintype`: `FiniteBoundPinning` for finite variable types.
- `finiteBoundPinning`: `FiniteBoundPinning` for arbitrary variable types.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ}

namespace Pinning

/-- Any list of ground bounds satisfied in some covariant solution of `Γ` is satisfied in a
finite covariant solution, provided `Γ` has a finite covariant solution. -/
theorem realize_bounds {k : ℕ} (B : List (GroundBound n (Fin k))) (Γ : List (LitT n (Fin k)))
    (hf : ∃ σ : Fin k → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ)
    (hs : ∃ ρ, Covariant.Sat ρ Γ ∧ ∀ b ∈ B, b.Holds (fun _ => false) ρ) :
    ∃ σ : Fin k → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ ∧
      ∀ b ∈ B, b.Holds (fun _ => false) (FTree.toTree ∘ σ) := by
  cases B with
  | nil =>
    obtain ⟨σ, hσ⟩ := hf
    exact ⟨σ, hσ, by simp⟩
  | cons b B =>
    obtain ⟨ρ, hΓ, hb⟩ := hs
    let ρ' := GroundCompiler.extend b.tree ρ
    let ψ := lift Γ _ ++ GroundCompiler.compile b.lower (Fin.castAdd _ b.var)
      b.tree (GroundCompiler.occurrenceVar b.tree)
    have hr : ρ' ∘ Fin.castAdd _ = ρ := funext (GroundCompiler.extend_original b.tree ρ)
    have hbb : if b.lower then b.tree.toTree ≤ ρ b.var else ρ b.var ≤ b.tree.toTree := by
      simpa only [GroundBound.Holds, treeLe_false_iff_le] using hb b (by simp)
    have hs' : Covariant.Sat ρ' ψ :=
      (sat_append ..).mpr ⟨(sat_lift ..).mpr (hr.symm ▸ hΓ),
        GroundCompiler.complete b.lower b.tree b.var ρ hbb⟩
    have hf' := (Ranked.Extension.satFin_iff
      (GroundCompiler.extension b.lower b.tree b.var Γ)).mpr ⟨⟨ρ', hs'⟩, hf⟩
    obtain ⟨σ, hσ, hB⟩ := realize_bounds (B.map (GroundBound.map (Fin.castAdd _))) ψ hf'
      ⟨ρ', hs', by
        simp only [List.forall_mem_map, GroundBound.holds_map, hr]
        exact fun q hq => hb q (by simp [hq])⟩
    obtain ⟨hbase, hbound⟩ := (sat_append ..).mp hσ
    refine ⟨σ ∘ Fin.castAdd _, (sat_lift ..).mp hbase, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · simpa only [GroundBound.Holds, treeLe_false_iff_le, Function.comp_apply] using
        GroundCompiler.sound q.lower q.tree (Fin.castAdd _ q.var)
          (GroundCompiler.occurrenceVar q.tree) hbound
    · exact hB (q.map (Fin.castAdd _)) (List.mem_map.mpr ⟨q, hq, rfl⟩)
termination_by B.length

/-- Every flat system over a finite variable type satisfies `FiniteBoundPinning`. -/
theorem finiteBoundPinning_fintype {V : Type*} [Fintype V] (Γ : List (LitT n V)) :
    FiniteBoundPinning Γ := by
  intro hf B hs
  let e := Fintype.equivFin V
  obtain ⟨δ, hδfin, hδ⟩ := hf
  choose D hD using hδfin
  obtain ⟨ρ, hΓ, hb⟩ := hs
  have he (τ : V → Tree n) : (τ ∘ e.symm) ∘ e = τ := by
    funext v
    simp
  obtain ⟨σ, hσ, hB⟩ := realize_bounds (B.map (GroundBound.map e)) (Γ.map (LitT.map e))
    ⟨D ∘ e.symm, (sat_rename ..).mpr (by
      simpa only [Function.comp_def, Equiv.symm_apply_apply, hD, ← satT_covariant] using hδ)⟩
    ⟨ρ ∘ e.symm, (sat_rename ..).mpr (by simpa only [he, ← satT_covariant] using hΓ), by
      simpa only [List.forall_mem_map, GroundBound.holds_map, he] using hb⟩
  refine ⟨FTree.toTree ∘ σ ∘ e, fun v => ⟨_, rfl⟩, ?_, ?_⟩
  · exact (satT_covariant ..).mpr ((sat_rename e (FTree.toTree ∘ σ) Γ).mp hσ)
  · exact fun b hm => hB (b.map e) (List.mem_map.mpr ⟨b, hm, rfl⟩)

end Pinning

/-- Every flat system satisfies `FiniteBoundPinning`, with no finiteness assumption on the ambient
variable carrier `V` (only the constraint list and bound list are finite). -/
theorem finiteBoundPinning {V : Type*} (χ : List (LitT n V)) : FiniteBoundPinning χ := by
  classical
  intro hf B hs
  let S : Finset V := (χ.flatMap LitT.vars ++ B.map GroundBound.var).toFinset
  let W := Option {v // v ∈ S}
  let tag : V → W := fun v => if h : v ∈ S then some ⟨v, h⟩ else none
  let pull (ρ : V → Tree n) : W → Tree n
    | none => Tree.bot
    | some v => ρ v.val
  have htag (ρ : V → Tree n) (v : V) (hv : v ∈ S) : pull ρ (tag v) = ρ v := by
    simp [pull, tag, hv]
  have hvar {l : LitT n V} (hl : l ∈ χ) {v : V} (hv : v ∈ l.vars) : v ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_append]
    exact Or.inl (List.mem_flatMap.mpr ⟨l, hl, hv⟩)
  have hbvar {b : GroundBound n V} (hb : b ∈ B) : b.var ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨b, hb, rfl⟩)
  let χ' := χ.map (LitT.map tag)
  let B' : List (GroundBound n W) := B.map (GroundBound.map tag)
  have hsat (ρ : V → Tree n) (hρ : SatT (fun _ => false) ρ χ) :
      SatT (fun _ => false) (pull ρ) χ' :=
    (satT_map ..).mpr fun l hl =>
      (holdsT_congr _ l fun v hv => htag ρ v (hvar hl hv)).mpr (hρ l hl)
  have hf' : SatisfiableIn IsFinite (fun _ => false) χ' := by
    obtain ⟨ρ, hc, ht⟩ := hf
    refine ⟨pull ρ, ?_, hsat ρ ht⟩
    rintro (_ | v)
    · exact ⟨.bot, rfl⟩
    · exact hc v.val
  obtain ⟨ρ, ht, hb⟩ := hs
  have hb' : ∀ b ∈ B', b.Holds (fun _ => false) (pull ρ) := by
    simp only [B', List.forall_mem_map, GroundBound.holds_map]
    intro b hm
    simpa only [GroundBound.Holds, Function.comp_apply, htag ρ b.var (hbvar hm)] using hb b hm
  obtain ⟨τ, hc, ht, hbτ⟩ := Pinning.finiteBoundPinning_fintype χ' hf' B'
    ⟨pull ρ, hsat ρ ht, hb'⟩
  refine ⟨τ ∘ tag, fun v => hc (tag v), (satT_map ..).mp ht, fun b hm => ?_⟩
  exact (GroundBound.holds_map ..).mp (hbτ (b.map tag) (List.mem_map.mpr ⟨b, hm, rfl⟩))

end DeciENSSE.Core.Full
