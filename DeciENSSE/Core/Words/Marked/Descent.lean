import DeciENSSE.Core.Words.Marked.Marks
import DeciENSSE.Tuple.Holes.Trie.Refinement

/-! # Marked descent with an explicit bound on word actions

The trie-shortening descent of the tuple library, instantiated on a two-coordinate transition
reader, preserves a `Mark` (two entering labels at cuts with equal residual suffixes). Each level
classifies final-letter markers, parses both words into blocks, attaches a junction checker,
shortens the parsed hole one level down, and expands the shortened blocks via `markedDictionary`.
For depth `d`, `K` word actions, and `N` states, the shortened pair has total length at most
`actionLengthBound N K d = 2 * (4 * ((K + N + 1) * 16^d) + 4)^((d + 1)²)`.

## Main declarations

- `actionLengthBound`: explicit total-length bound in `N`, `K`, and `d`.
- `exists_short_marked_of_actions`: bounded-depth marked holes shorten within `actionLengthBound`.
-/

namespace DeciENSSE.Core.Words.Marked

open Tuple Tuple.Holes.Trie Tuple.Holes.Trie.Reader Tuple.Holes.Trie.Block Finset

variable {α S μ : Type}

private theorem block_actions (D : Reader (Fin 2) (α ⊕ μ) S) [Fintype S] {K : ℕ}
    (h : ActionBound D.step K) : ActionBound D.derived.step (K + Fintype.card S) := by
  classical
  obtain ⟨A, ha, hall⟩ := h
  let constants := (univ : Finset S).image (Function.const S)
  refine ⟨A ∪ constants, (card_union_le ..).trans (Nat.add_le_add ha
    (card_image_le.trans_eq card_univ)), ?_⟩
  exact Block.actions_closed D.step D.start _ (fun w => mem_union_left _ (hall w))
    (fun q => mem_union_right _ (mem_image_of_mem _ (mem_univ q)))

private def Small (W : Fin 2 → List α) := ∀ i, (W i).length ≤ 1

private theorem depth_zero {W : Fin 2 → List α} (h : DepthLE W 0) : Small W := by
  intro i
  by_cases hnil : W i = []
  · simp [hnil]
  · have hlen := h _ _ (Chain.one hnil ⟨i, List.suffix_refl _⟩)
    omega

private def Result [DecidableEq α] (D : Reader (Fin 2) α S) (i j : Fin 2)
    (s t : Label (Fin 2) α S) (d Q : ℕ) : Prop :=
  ∃ U, D.IsHole U ∧ Mark D U i j s t ∧ (support U).card ≤ Q ^ (d + 1) ∧
    ∀ e, (U e).length ≤ Q ^ ((d + 1) ^ 2)

private theorem base [DecidableEq α] (D : Reader (Fin 2) α S) (W : Fin 2 → List α)
    {i j s t} (hW : D.IsHole W) (h : Mark D W i j s t) (small : Small W) (d R : ℕ) :
    Result D i j s t d (4 * R + 4) := by
  refine ⟨W, hW, h, (card_support_le_of_length_le_one small).trans ?_, fun e =>
    (small e).trans (Nat.one_le_pow _ _ (by omega))⟩
  calc
    2 ≤ (4 * R + 4) ^ 1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- With at most two final-letter markers, the derived block automaton and junction checker grow
the combined action-and-state budget by a factor of at most `16`. -/
private theorem level_budget (N K m : ℕ) (hm : m ≤ 2) :
    (K + N) * ((2 + m) * m + 2) + N * ((2 + m) + 1) + 1 ≤ (K + N + 1) * 16 := by
  have h₁ : (2 + m) * m + 2 ≤ 10 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_left hm 2) hm) 2
  have h₂ := Nat.mul_le_mul_left (K + N) h₁
  have h₃ : N * ((2 + m) + 1) ≤ N * 5 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The top-level descent budget dominates the number of word actions. -/
private theorem actions_le_budget {K N R d : ℕ} (budget : (K + N + 1) * 16 ^ d ≤ R) : K ≤ R :=
  (show K ≤ K + N + 1 by omega).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 16 ^ d)).trans budget)

/-- With `Q = 4 * R + 4`, at most `Q^(d + 1)` block contents, `K ≤ R` word actions, and at most two
markers, expanding through the marked dictionary multiplies word length by at most `Q^(d + 2)`. -/
private theorem level_factor {a K R m d : ℕ} (ha : a ≤ (4 * R + 4) ^ (d + 1)) (hK : K ≤ R)
    (hm : m ≤ 2) : 2 * a * (2 * K) + m + 1 ≤ (4 * R + 4) ^ (d + 1 + 1) := by
  have hp : 1 ≤ (4 * R + 4) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have le := Nat.mul_le_mul ha hK
  rw [pow_succ]
  nlinarith

/-- Length-bound exponent step across one descent level. -/
private theorem length_exponent (d : ℕ) : (d + 1) ^ 2 + (d + 1 + 1) ≤ (d + 1 + 1) ^ 2 := by
  nlinarith

/-- **Marked descent.** Shortens a depth-`d` hole while preserving a mark by parsing into blocks at
final-letter markers, attaching a junction checker, recursing at depth `d - 1`, and expanding back
through a marked dictionary. -/
private theorem descend (d : ℕ) {α S : Type} [DecidableEq α] [Fintype S]
    (D : Reader (Fin 2) α S) (W : Fin 2 → List α) (hW : D.IsHole W)
    {i j s t} (h : Mark D W i j s t) (depth : Small W ∨ DepthLE W d)
    {K R : ℕ} (acts : ActionBound D.step K) (budget : (K + Fintype.card S + 1) * 16 ^ d ≤ R) :
    Result D i j s t d (4 * R + 4) := by
  rcases depth with sh | hd
  · exact base D W hW h sh d R
  cases d with
  | zero => exact base D W hW h (depth_zero hd) 0 R
  | succ d =>
    -- Phase 1: Classify final-letter markers and parse both words into blocks.
    let M := markers W
    let γ := {a // a ∉ M}
    let μ := {a // a ∈ M}
    let e : α ≃ γ ⊕ μ := classify M
    let L := D.transport e
    choose B linked hex using exists_classified_parse W
    have parsed : (fun k => expand (B k)) = fun k => (W k).map e := funext hex
    have hole := (derived_isHole_iff L B linked).mpr (parsed ▸ transport_isHole D e hW)
    obtain ⟨l, l', markB, own⟩ := parse_mark L linked (parsed ▸ mark_transport D e h)
    have dep := parsed ▸ depth_map e hd
    have finalMarker (m : μ) : Rest (fun k => expand (B k)) [Sum.inr m] :=
      parsed ▸ rest_classified_marker W m
    have nextDepth : Small B ∨ DepthLE B d := by
      cases d with
      | zero => exact Or.inl (length_le_one_of_depth_one linked finalMarker dep)
      | succ d => exact Or.inr (by simpa using depth_step linked finalMarker dep)
    -- Phase 2: Attach the junction checker, update the action/state budget, and recurse.
    let ε := junctionStep (ι := Fin 2) (α := γ) (μ := μ)
    let init (k : Fin 2) : Option (Fin 2 ⊕ μ) := some (.inl k)
    let ok (q : Option (Fin 2 ⊕ μ)) := q ≠ none
    let E := L.derived.check ε init ok
    have checked : E.IsHole B := (check_iff ..).mpr ⟨hole,
      fun k => (run_junction_iff (.inl k) (B k)).mpr (linked k)⟩
    obtain ⟨ls, lt, hls, hlt, marked⟩ := mark_check L.derived ε init ok markB
    let N := Fintype.card S
    let m := Fintype.card μ
    let K' := (K + N) * ((2 + m) * m + 2)
    have hL : ActionBound L.step K := actionBound_map acts e.symm
    have nextActions : ActionBound E.step K' := actionBound_product (block_actions L hL)
      (by simpa [m] using (actionBound_junction (ι := Fin 2) (α := γ) (μ := μ)))
    have hm : m ≤ 2 := by simpa [m, μ, M] using card_markers_le W
    have stepBudget : K' + Fintype.card (S × Option (Fin 2 ⊕ μ)) + 1 ≤ (K + N + 1) * 16 := by
      simpa [K', m, N] using level_budget N K m hm
    have nextBudget := (Nat.mul_le_mul_right (16 ^ d) stepBudget).trans
      (show (K + N + 1) * 16 * 16 ^ d ≤ R by
        simpa [N, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using budget)
    obtain ⟨U, hU, hmarkU, hcard, hlen⟩ :=
      descend d E B checked marked nextDepth nextActions nextBudget
    -- Phase 3: Compress shortened block contents with a marked dictionary and expand back.
    obtain ⟨hu, valid⟩ := (check_iff ..).mp hU
    have links k : Linked (.inl k) (U k) := (run_junction_iff (.inl k) (U k)).mp (valid k)
    have markU : Mark L.derived U i j l l' := hls ▸ hlt ▸ mark_forget L.derived ε init ok hmarkU
    let A := (support U).image Block.content
    have used k b (hb : b ∈ U k) : b.content ∈ A := mem_image_of_mem _ (mem_support.mpr ⟨k, hb⟩)
    obtain ⟨n, liftMark⟩ := expand_mark L (K := K) used links markU own
    let C := markedDictionary (fun q a => L.step q (.inl a)) A (actionBound_map hL Sum.inl) n
    let V k := expand ((U k).map (C.dict.rename L))
    have holeV : L.IsHole V :=
      (derived_isHole_iff L _ (fun k => C.dict.rename_linked L (links k))).mp
        (C.dict.isHole_rename L used hu)
    obtain ⟨vCard, vLen, _⟩ := C.dict.expand_size L U used
    have factor : 2 * A.card * (2 * K) + m + 1 ≤ (4 * R + 4) ^ (d + 1 + 1) :=
      level_factor (card_image_le.trans hcard) (actions_le_budget budget) hm
    refine ⟨fun k => (V k).map e.symm, untransport_isHole D e holeV,
      mark_untransport D e (liftMark C), ?_, ?_⟩
    · rw [support_map]
      exact card_image_le.trans (vCard.trans (by omega))
    · intro k
      have hk : 2 * A.card * (2 * K) + 1 ≤ (4 * R + 4) ^ (d + 1 + 1) := by omega
      rw [List.length_map]
      apply ((vLen k).trans (Nat.mul_le_mul (hlen k) hk)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (length_exponent d)
termination_by d

/-- Total-length bound for a depth-`d` pair on an `N`-state table with at most `K` word actions. -/
def actionLengthBound (N K d : ℕ) : ℕ := 2 * (4 * ((K + N + 1) * 16 ^ d) + 4) ^ ((d + 1) ^ 2)

/-- Every bounded-depth two-coordinate transition-reader hole shortens within `actionLengthBound`
while retaining two prescribed entering labels at cuts with equal residual suffixes. -/
theorem exists_short_marked_of_actions [DecidableEq α] [Fintype S] (D : Reader (Fin 2) α S)
    (W : Fin 2 → List α) (hW : D.IsHole W) {i j s t} (h : Mark D W i j s t) {d : ℕ}
    (depth : ∀ x, (Tuple.Holes.restLengths W univ x).card ≤ d) {K : ℕ}
    (acts : ActionBound D.step K) :
    ∃ U, D.IsHole U ∧ Mark D U i j s t ∧
      Tuple.Readers.totalLength U ≤ actionLengthBound (Fintype.card S) K d := by
  obtain ⟨U, hh, hm, _, hl⟩ := descend d D W hW h (Or.inr (depthLE_of_restLengths depth))
    acts le_rfl
  exact ⟨U, hh, hm, (Finset.sum_le_sum fun k _ => hl k).trans (by simp [actionLengthBound])⟩

end DeciENSSE.Core.Words.Marked
