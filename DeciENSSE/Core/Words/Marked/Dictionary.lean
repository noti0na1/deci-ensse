import Mathlib.Algebra.BigOperators.Ring.Finset
import DeciENSSE.Tuple.Holes.Trie.Size

/-! # Dictionaries preserving a cut at a fixed distance from the right end

Splitting every word in a finite set `A` at distance `n` from its right end decomposes compression
into two layers: one dictionary of the tuple library for the distinct right pieces, and one
separate dictionary for the left pieces sharing each right piece. Compressing a word by its left
dictionary followed by the right dictionary compresses every marked suffix of length `n` once and
retains the cut before it. Coherence of the composite paths reduces to coherence of the component
dictionaries (`coherent_across`), while the edge budget at most doubles (`markedDictionary`).

## Main declarations

- `MarkedDictionary`: a dictionary exposing a shared compressed path for every suffix of length `n`.
- `markedDictionary`: construction achieving at most twice the ordinary action budget.
-/

namespace DeciENSSE.Core.Words.Marked

open Tuple Tuple.Holes.Trie Tuple.Holes.Trie.Path Finset

variable {α S : Type} [DecidableEq α]

private def leftPart (n : ℕ) (x : List α) := x.take (x.length - n)
private def rightPart (n : ℕ) (x : List α) := x.drop (x.length - n)

private theorem same_suffix {β : Type} {p q w : List β} (hp : p <:+ w) (hq : q <:+ w)
    (h : p.length = q.length) : p = q :=
  (List.suffix_of_suffix_length_le hp hq h.le).eq_of_length h

private theorem path_length_le {α : Type} (p : List (Chunk α)) :
    p.length ≤ (original p).length := by
  simpa using (Path.sublist p).length_le

/-- A dictionary exposing an explicit factorization of each compressed path at right distance
`n`. -/
structure MarkedDictionary (δ : S → α → S) (A : Finset (List α)) (K n : ℕ) where
  /-- Underlying compressed dictionary with twice the ordinary action budget. -/
  dict : Dictionary δ A (2 * K)
  /-- Shared compressed path assigned to each right piece. -/
  tailPath : List α → List (Chunk α)
  /-- Every word ending with a length-`n` suffix `y` factors at the start of `tailPath y`. -/
  cut : ∀ x y, x ++ y ∈ A → y.length = n →
    ∃ p, dict.path (x ++ y) = p ++ tailPath y ∧ original p = x

/-- A compressed suffix extending strictly past its right piece covers the full original right
piece of length `n`, so no other word sharing its letters can have a strictly longer compressed
right piece. -/
private theorem crossing {A : Finset (List α)} {K n : ℕ} {δ : S → α → S}
    (D : Dictionary δ (A.image (rightPart n)) K)
    (L : List α → List (Chunk α)) (hL : ∀ x ∈ A, original (L x) = leftPart n x)
    {x z : List α} (hx : x ∈ A) (hz : z ∈ A) {p q : List (Chunk α)}
    (hp : p <:+ L x ++ D.path (rightPart n x)) (hq : q <:+ L z ++ D.path (rightPart n z))
    (he : letters p = letters q) (hc : (D.path (rightPart n x)).length < p.length) :
    (D.path (rightPart n z)).length ≤ (D.path (rightPart n x)).length := by
  let r := D.path (rightPart n x)
  let s := D.path (rightPart n z)
  have hr : original r = rightPart n x := D.original_eq _ (mem_image_of_mem _ hx)
  have hs : original s = rightPart n z := D.original_eq _ (mem_image_of_mem _ hz)
  change r.length < p.length at hc
  change s.length ≤ r.length
  by_contra! hlt
  let v := s.drop (s.length - r.length)
  have hvl : v.length = r.length := by simp [v]; omega
  have hpl : p.length = q.length := by simpa using congrArg List.length he
  have hrp : r <:+ p := List.suffix_of_suffix_length_le (List.suffix_append (L x) r) hp hc.le
  have hvs : v <:+ s := List.drop_suffix ..
  have hvq : v <:+ q := List.suffix_of_suffix_length_le
    (hvs.trans (List.suffix_append (L z) s)) hq (by omega)
  have hrq : letters r <:+ letters q := by rw [← he]; exact hrp.map Prod.snd
  have eqv : r = v := D.coherent _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz)
    r v (List.suffix_refl _) hvs (same_suffix hrq (hvq.map Prod.snd) (by simp [hvl]))
  obtain ⟨a, ha⟩ := hvs
  have ha' : 0 < a.length := by
    have hlen := congrArg List.length ha
    simp at hlen
    omega
  have ho : (original r).length < (original s).length := by
    rw [eqv, ← ha, original_append, List.length_append]
    have hpa := path_length_le a
    omega
  have leftPos : 0 < (leftPart n x).length := by
    have hle := hp.length_le
    change p.length ≤ (L x ++ r).length at hle
    simp only [List.length_append] at hle
    have hbound := path_length_le (L x)
    rw [hL _ hx] at hbound
    omega
  rw [hr, hs] at ho
  simp only [leftPart, rightPart, List.length_take, List.length_drop] at leftPos ho
  omega

/-- Left pieces of words in `A` sharing right piece `r`. -/
private def leftGroup (A : Finset (List α)) (n : ℕ) (r : List α) : Finset (List α) :=
  (A.filter fun x => rightPart n x = r).image (leftPart n)

private theorem mem_leftGroup {A : Finset (List α)} {n : ℕ} {x : List α} (hx : x ∈ A) :
    leftPart n x ∈ leftGroup A n (rightPart n x) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl⟩)

/-- **Coherence across the split.** Two equal-letter suffixes of composite paths, the first
extending strictly past its right piece, must coincide: both cross their right pieces, which then
match (`crossing`), placing both left remainders in the same left dictionary. -/
private theorem coherent_across {A : Finset (List α)} {K n : ℕ} {δ : S → α → S}
    (D : Dictionary δ (A.image (rightPart n)) K) (E : ∀ r, Dictionary δ (leftGroup A n r) K)
    {x z : List α} (hx : x ∈ A) (hz : z ∈ A) {p q : List (Chunk α)}
    (hp : p <:+ (E (rightPart n x)).path (leftPart n x) ++ D.path (rightPart n x))
    (hq : q <:+ (E (rightPart n z)).path (leftPart n z) ++ D.path (rightPart n z))
    (he : letters p = letters q) (hc : (D.path (rightPart n x)).length < p.length) : p = q := by
  let L (x : List α) := (E (rightPart n x)).path (leftPart n x)
  let T (x : List α) := D.path (rightPart n x)
  have hR (x) (hx : x ∈ A) : rightPart n x ∈ A.image (rightPart n) := mem_image_of_mem _ hx
  have hL (x) (hx : x ∈ A) : original (L x) = leftPart n x :=
    (E _).original_eq _ (mem_leftGroup hx)
  have hT (x) (hx : x ∈ A) : original (T x) = rightPart n x := D.original_eq _ (hR x hx)
  have hpq : p.length = q.length := by simpa using congrArg List.length he
  -- Step 1: By `crossing` in both directions, `T x` and `T z` have equal length and coincide.
  have h₁ := crossing D L hL hx hz hp hq he hc
  change (T x).length < p.length at hc
  have hc' : (T z).length < q.length := by change (T z).length ≤ (T x).length at h₁; omega
  have h₂ := crossing D L hL hz hx hq hp he.symm hc'
  have hlen : (T x).length = (T z).length := Nat.le_antisymm h₂ h₁
  obtain ⟨a, hap⟩ := List.suffix_of_suffix_length_le (List.suffix_append (L x) (T x)) hp hc.le
  obtain ⟨b, hbq⟩ := List.suffix_of_suffix_length_le (List.suffix_append (L z) (T z)) hq hc'.le
  subst p; subst q
  have ht : T x = T z := D.coherent _ (hR x hx) _ (hR z hz) _ _
    (List.suffix_refl _) (List.suffix_refl _)
    (same_suffix (show letters (T x) <:+ letters (b ++ T z) by
      rw [← he]; exact (List.suffix_append a (T x)).map Prod.snd)
      ((List.suffix_append b (T z)).map Prod.snd) (by simpa using hlen))
  -- Step 2: Equal right pieces place both left remainders in the same left dictionary `E`.
  have hkey := (hT x hx).symm.trans ((congrArg original ht).trans (hT z hz))
  have ha : a <:+ L x := List.suffix_append_self_iff.mp hp
  have hb : b <:+ L z := List.suffix_append_self_iff.mp hq
  change b <:+ (E (rightPart n z)).path _ at hb
  rw [← hkey] at hb
  have hz' := mem_leftGroup (n := n) hz
  rw [← hkey] at hz'
  rw [letters_append, letters_append, ht, List.append_cancel_right_eq] at he
  rw [(E _).coherent _ (mem_leftGroup hx) _ hz' _ _ ha hb he, ht]

/-- Construct a marked dictionary retaining right distance `n` at most doubling the action
budget. -/
noncomputable def markedDictionary (δ : S → α → S) (A : Finset (List α)) {K : ℕ}
    (hK : ActionBound δ K) (n : ℕ) : MarkedDictionary δ A K n := by
  classical
  -- Build the common right dictionary `D` and one left dictionary `E r` per right piece `r`.
  let R := A.image (rightPart n)
  let group (r : List α) := A.filter fun x => rightPart n x = r
  let G (r : List α) := leftGroup A n r
  let D := Dictionary.ofActions δ R hK
  let E (r : List α) := Dictionary.ofActions δ (G r) hK
  let L (x : List α) := (E (rightPart n x)).path (leftPart n x)
  let T (x : List α) := D.path (rightPart n x)
  let path (x : List α) := L x ++ T x
  have hG (x) (hx : x ∈ A) : leftPart n x ∈ G (rightPart n x) := mem_leftGroup hx
  have hR (x) (hx : x ∈ A) : rightPart n x ∈ R := mem_image_of_mem _ hx
  have hL (x) (hx : x ∈ A) : original (L x) = leftPart n x := (E _).original_eq _ (hG x hx)
  have hT (x) (hx : x ∈ A) : original (T x) = rightPart n x := D.original_eq _ (hR x hx)
  -- Coherence of composite paths via `coherent_across` and coherence of `D`.
  have coherent (x) (hx : x ∈ A) (z) (hz : z ∈ A) (p q : List (Chunk α))
      (hp : p <:+ path x) (hq : q <:+ path z) (he : letters p = letters q) : p = q := by
    by_cases h₁ : (T x).length < p.length
    · exact coherent_across D E hx hz hp hq he h₁
    by_cases h₂ : (T z).length < q.length
    · exact (coherent_across D E hz hx hq hp he.symm h₂).symm
    exact D.coherent _ (hR x hx) _ (hR z hz) _ _
      (List.suffix_of_suffix_length_le hp (List.suffix_append (L x) (T x)) (Nat.le_of_not_gt h₁))
      (List.suffix_of_suffix_length_le hq (List.suffix_append (L z) (T z)) (Nat.le_of_not_gt h₂)) he
  -- Edge budget: every reverse-trie edge comes from either `D` or some `E r`.
  let edges (r : List α) := trieEdges ((G r).image (fun x => letters ((E r).path x)))
  let rightEdges := trieEdges (R.image (fun r => letters (D.path r)))
  let tagged (r : List α) := (edges r).image (· ++ letters (D.path r))
  have sub : trieEdges (A.image (fun x => letters (path x))) ⊆ rightEdges ∪ R.biUnion tagged := by
    intro v hv
    obtain ⟨hn, _, hw, hs⟩ := mem_trieEdges.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    change v <:+ letters (L x ++ T x) at hs
    rw [letters_append] at hs
    by_cases hlen : v.length ≤ (letters (T x)).length
    · exact mem_union_left _ (mem_trieEdges.mpr ⟨hn, _, mem_image_of_mem _ (hR x hx),
        List.suffix_of_suffix_length_le hs (List.suffix_append ..) hlen⟩)
    · obtain ⟨w, rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append ..) hs (by omega)
      have hw : w ≠ [] := by rintro rfl; simp at hlen
      exact mem_union_right _ (mem_biUnion.mpr ⟨_, hR x hx, mem_image_of_mem _
        (mem_trieEdges.mpr ⟨hw, _, mem_image_of_mem _ (hG x hx),
          List.suffix_append_self_iff.mp hs⟩)⟩)
  have hsum : ∑ r ∈ R, (group r).card = A.card := by
    apply (sum_card_fiberwise_eq_card_filter A R (rightPart n)).trans
    rw [filter_eq_self.mpr hR]
  have hbudget : (R.biUnion tagged).card ≤ 2 * A.card * K := by
    calc
      _ ≤ ∑ r ∈ R, (tagged r).card := card_biUnion_le
      _ ≤ ∑ r ∈ R, 2 * (group r).card * K := sum_le_sum fun r _ =>
        card_image_le.trans ((E r).bound.trans (by
          have hcard : (G r).card ≤ (group r).card := card_image_le
          gcongr))
      _ = 2 * A.card * K := by rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
  let C : Dictionary δ A (2 * K) := {
    path := path
    original_eq := fun x hx => by
      dsimp only [path]
      rw [original_append, hL x hx, hT x hx]
      exact List.take_append_drop ..
    valid := fun x hx q => valid_append.mpr ⟨(E _).valid _ (hG x hx) q, D.valid _ (hR x hx) _⟩
    coherent := coherent
    bound := by
      have hr : rightEdges.card ≤ 2 * A.card * K := D.bound.trans (by
        have hcard : R.card ≤ A.card := card_image_le
        gcongr)
      exact (card_le_card sub).trans ((card_union_le ..).trans
        ((Nat.add_le_add hr hbudget).trans_eq (by ring))) }
  refine ⟨C, D.path, fun x y hx hy => ⟨L (x ++ y), ?_, ?_⟩⟩
  · simp [C, path, T, rightPart, ← hy]
  · simpa [leftPart, ← hy] using hL _ hx

end DeciENSSE.Core.Words.Marked
