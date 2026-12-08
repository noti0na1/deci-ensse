import DeciENSSE.Core.Full.TopGraphs
import DeciENSSE.Core.Mixed.Classes.ClassTransfer
import DeciENSSE.Core.Mixed.Extract.Decide

/-! # Regular realization and entailment

Combining `Core.Full.TopGraphs` with `satisfiable_regular` shows that any flat system together with
finitely many comparisons against regular graph unfoldings admits a regular solution whenever it
admits an arbitrary solution (`regularize`). This discharges both `regular_bound_realization` and
`regular_class_extension`, proving that regular-tree and arbitrary-tree existential entailment
coincide (`existsEntailsTReg_iff_existsEntailsT`) and yielding `decideExistsEntailsReg`.

## Main declarations

- `regularize`: regular solutions preserving finitely many regular graph bounds.
- `regular_bound_realization`, `regular_class_extension`: transfer obligations for regular trees.
- `existsEntailsTReg_iff_existsEntailsT`: equivalence of regular and arbitrary entailment.
- `decideExistsEntailsReg`, `decideExistsEntailsReg_correct`: computable regular-tree decider.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ}

/-- Any satisfiable flat system with finitely many graph-unfolding bounds admits a regular solution
satisfying the same bounds, obtained by appending `TopGraphs.equations g` and applying
`satisfiable_regular`. -/
theorem regularize {V I : Type*} [Fintype V] [Fintype I]
    (c : Fin n → Bool) (χ : List (LitT n V)) (g : I → RGraph n)
    (B : List (TopGraphs.GraphBound V I))
    (hs : ∃ ρ, SatT c ρ χ ∧ ∀ b ∈ B, b.Holds c g ρ) :
    ∃ τ, (∀ v, Full.IsRegular (τ v)) ∧ SatT c τ χ ∧ ∀ b ∈ B, b.Holds c g τ := by
  let ext : List (LitT n (V ⊕ TopGraphs.States g)) :=
    χ.map (LitT.map Sum.inl) ++ (TopGraphs.equations g).map (LitT.map Sum.inr) ++
      B.map (TopGraphs.GraphBound.toLit g)
  have hsat : ∃ ρ, SatT c ρ ext := by
    obtain ⟨ρ, hρ, hB⟩ := hs
    refine ⟨Sum.elim ρ (TopGraphs.values g), ?_⟩
    simp only [ext, satT_append, satT_map]
    refine ⟨⟨by simpa [Function.comp_def] using hρ,
      (TopGraphs.sat_equations c g _).mpr (TopGraphs.values_model g)⟩, ?_⟩
    intro l hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    exact (b.holds_toLit c g (Sum.elim ρ (TopGraphs.values g)) rfl).mpr (hB b hb)
  obtain ⟨τ, hreg, hτ⟩ := satisfiable_regular c hsat
  simp only [ext, satT_append, satT_map] at hτ
  have hval : τ ∘ Sum.inr = TopGraphs.values g :=
    TopGraphs.model_unique g ((TopGraphs.sat_equations c g _).mp hτ.1.2)
  refine ⟨τ ∘ Sum.inl, fun v => hreg (.inl v), hτ.1.1, fun b hb => ?_⟩
  exact (b.holds_toLit c g τ hval).mp (hτ.2 _ (List.mem_map_of_mem hb))

/-- Every jointly satisfiable finite list of ground bounds admits a regular solution. -/
theorem regular_bound_realization {V : Type*} [Fintype V]
    (c : Fin n → Bool) (χ : List (LitT n V)) : BoundRealization Full.IsRegular c χ := by
  classical
  intro B hs
  have hg : ∀ i : Fin B.length, ∃ g : RGraph n, g.unfold = (B.get i).tree.toTree := fun i =>
    (Characterization.unfold_range_iff _).mpr
      (Characterization.subtrees_finite_of_domain_finite _
        (Characterization.domain_toTree_finite (B.get i).tree))
  choose g hg using hg
  let bounds : List (TopGraphs.GraphBound V (Fin B.length)) :=
    (List.finRange B.length).map fun i => ⟨(B.get i).var, i, (B.get i).lower⟩
  have hb (ρ : V → Tree n) (i : Fin B.length) :
      TopGraphs.GraphBound.Holds c g ρ ⟨(B.get i).var, i, (B.get i).lower⟩ ↔
        (B.get i).Holds c ρ := by
    simp only [TopGraphs.GraphBound.Holds, hg, GroundBound.Holds]
  obtain ⟨ρ, hρ, hB⟩ := hs
  obtain ⟨τ, hc, ht, hτ⟩ := regularize c χ g bounds ⟨ρ, hρ, by
    simp only [bounds, List.forall_mem_map]
    intro i _
    exact (hb ρ i).mpr (hB _ (List.get_mem B i))⟩
  refine ⟨τ, hc, ht, fun b hbB => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hbB
  exact (hb τ i).mp (hτ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- Pinning both lower and upper graph bounds on every visible variable keeps any regular visible
tuple fixed while choosing regular hidden witnesses. -/
theorem regular_class_extension {X Z : Type*} [Fintype X] [Fintype Z]
    (c : Fin n → Bool) (ψ : List (LitT n (X ⊕ Z))) : ClassExtension Full.IsRegular c ψ := by
  classical
  intro ρ hρ he
  choose g hg using hρ
  let B : List (TopGraphs.GraphBound (X ⊕ Z) X) :=
    Finset.univ.toList.flatMap fun x => [⟨.inl x, x, true⟩, ⟨.inl x, x, false⟩]
  obtain ⟨σ, hσ⟩ := he
  have hb : ∀ b ∈ B, b.Holds c g (Sum.elim ρ σ) := by
    simp only [B, List.forall_mem_flatMap]
    intro x _
    simp [TopGraphs.GraphBound.Holds, hg, treeLe_refl]
  obtain ⟨τ, hc, ht, hbτ⟩ := regularize c ψ g B ⟨_, hσ, hb⟩
  have hv (x : X) : τ (.inl x) = ρ x := by
    have hlo := hbτ ⟨.inl x, x, true⟩ (by simp [B])
    have hhi := hbτ ⟨.inl x, x, false⟩ (by simp [B])
    change Tree.Le c (g x).unfold (τ (.inl x)) at hlo
    change Tree.Le c (τ (.inl x)) (g x).unfold at hhi
    rw [hg x] at hlo hhi
    exact treeLe_antisymm hhi hlo
  refine ⟨fun z => τ (.inr z), fun z => hc (.inr z), ?_⟩
  have heq : Sum.elim ρ (fun z => τ (.inr z)) = τ := by
    funext v
    cases v with
    | inl x => exact (hv x).symm
    | inr z => rfl
  rwa [heq]

/-- Regular-tree and arbitrary-tree existential entailment coincide for every finite variable type
and variance. -/
theorem existsEntailsTReg_iff_existsEntailsT {X Z : Type*} [Fintype X] [Fintype Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTReg c φ ψ ↔ ExistsEntailsT c φ ψ :=
  existsEntailsTReg_iff_of_transfer (regular_bound_realization c φ).observations
    (regular_class_extension c ψ)

/-- Computable decision procedure for full-signature existential entailment over regular trees. -/
def decideExistsEntailsReg {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (ExistsEntailsTReg c φ ψ) :=
  letI := decideExistsEntails c φ ψ
  decidable_of_iff _ (existsEntailsTReg_iff_existsEntailsT c φ ψ).symm

/-- `decideExistsEntailsReg` returns `true` if and only if `ExistsEntailsTReg c φ ψ` holds. -/
theorem decideExistsEntailsReg_correct {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    @decide _ (decideExistsEntailsReg c φ ψ) = true ↔ ExistsEntailsTReg c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsReg c φ ψ)

end DeciENSSE.Core.Mixed
