import DeciENSSE.Core.Mixed.Extract.ExtractModel
import DeciENSSE.Certificate
import DeciENSSE.Main

/-! # Certificates for a plain subtype query

The consequent `query x y` consists of a single copy literal with no hidden variables. It has no
facts and no forbidden roots, so (I0) and (U) hold automatically (`plainQuery_conditions`). Because
every copy move preserves the word, every hole has diagonal form `w♯w`, where some solution of the
antecedent violates `⊤`-cone or `⊥`-cone inclusion at `w` (`plainQuery_isHole_iff`). Consequently,
every counterexample word has kind `.hole` and length `2 * |w| + 1` for some unsafe word `w`
(`plainQuery_certificate_length_iff`).

## Main declarations

- `plainQuery_conditions`: conditions (I0) and (U) always hold for a plain query.
- `PlainQueryUnsafe`, `plainQuery_isHole_iff`: extracted holes are precisely diagonal pairs `(w, w)`
  of unsafe words.
- `plainQuery_certificate_kind`, `plainQuery_certificate_length_iff`: every certificate is a hole
  word, and the achievable certificate lengths are `2 * |w| + 1` for unsafe words `w`.
-/

namespace DeciENSSE

open Core.Full Core.Mixed

variable {n k : ℕ} {c : Fin n → Bool}

/-- The core translation of `query x y` is a single visible copy literal. -/
theorem splitFull_query (x y : V k) :
    splitFull (query (n := n) x y) = [.le (.inl x) (.inl y)] := by
  simp only [splitFull, query, List.map_cons, List.map_nil, toCoreFull, LitT.map,
    finSumFinEquiv_symm_apply_castAdd]

/-- A path of moves in `[.le x y]` either stays fixed or crosses once at the same word (from `x` to
`y` with sign `false`, or from `y` to `x` with sign `true`). -/
private theorem copy_path {Y : Type*} {x y : Y} {a b : Config n Y}
    (path : Moves c [.le x y] a b) :
    a = b ∨ ∃ w, (a = (x, false, w) ∧ b = (y, false, w)) ∨
      (a = (y, true, w) ∧ b = (x, true, w)) := by
  induction path with
  | refl => exact Or.inl rfl
  | tail _ step ih =>
    cases step with
    | copyPlus mem | copyMinus mem =>
      simp only [List.mem_singleton, LitT.le.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      rcases ih with rfl | ⟨w, ⟨rfl, eq⟩ | ⟨rfl, eq⟩⟩ <;> grind
    | fLePush _ mem | fLePop _ mem | leFPop _ mem | leFPush _ mem => simp at mem

variable (φ : PlainConstraint n k) (x y : V k)

local notation "ante" => List.map toCoreFull (liftConstraint φ)
local notation "consq" => splitFull (query (n := n) x y)

/-- A plain query has no facts for (I0) and no forbidden roots for (U). -/
theorem plainQuery_conditions : CondI0 c ante consq ∧ CondU c ante consq := by
  rw [splitFull_query]
  constructor
  · intro a ha
    obtain ⟨_, fact, _⟩ := mem_leastClosure.mp ha
    cases fact with
    | bot mem | top mem => simp at mem
  · intro _ _ _ neg _
    cases neg with
    | fLe mem | leF mem => simp at mem

/-- A word `w` is unsafe for `φ ⊨ x ≤ y` when some solution of `φ` violates `⊤`-cone inclusion
from `x` to `y` or `⊥`-cone inclusion from `y` to `x` at `w`. -/
def PlainQueryUnsafe (c : Fin n → Bool) (φ : PlainConstraint n k) (x y : V k)
    (w : List (Fin n)) : Prop :=
  ∃ ρ, PlainSat c ρ φ ∧
    ((w ∈ leaf c (ρ x) false ∧ w ∉ leaf c (ρ y) false) ∨
     (w ∈ leaf c (ρ y) true ∧ w ∉ leaf c (ρ x) true))

/-- For a satisfiable plain antecedent, `(u, t)` is a hole of an extracted instance of `query x y`
if and only if `u = t` and `t` is unsafe. -/
theorem plainQuery_isHole_iff (hφ : PlainSatisfiable c φ) (u t : List (Fin n)) :
    (∃ p q, (extractedInstance c ante consq p q).IsHole u t) ↔
      u = t ∧ PlainQueryUnsafe c φ x y t := by
  have sat : ∃ ρ, SatT c ρ ante := by simpa only [sat_toCoreFull, sat_lift] using hφ
  have unit := (plainQuery_conditions (c := c) φ x y).2
  constructor
  · rintro ⟨p, q, hole⟩
    obtain ⟨_, path, missing⟩ := (extractedInstance_isHole_iff p q sat unit u t).mp hole
    obtain ⟨_, ρ, hs, model, _⟩ := extractedInstance_hole_countermodel sat unit hole
    have seed : (p.1, p.2, t) ∈ configSet c ρ := model ▸ mem_seedClosure.mpr (Or.inr .refl)
    rw [← model] at missing
    rw [splitFull_query] at path
    rcases copy_path path with eq | ⟨w, ⟨src, dst⟩ | ⟨src, dst⟩⟩
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at eq
      exact (missing (eq.1 ▸ eq.2.1 ▸ eq.2.2 ▸ seed)).elim
    all_goals
      simp only [Prod.mk.injEq, Sum.inl.injEq] at src dst
      obtain ⟨hx, sign, rfl⟩ := src
      obtain ⟨hy, sign', rfl⟩ := dst
      rw [hx, sign] at seed
      rw [hy, sign'] at missing
      refine ⟨rfl, ρ, (sat_lift c ρ φ).mp ((sat_toCoreFull c ρ _).mp hs), ?_⟩
    · exact Or.inl ⟨seed, missing⟩
    · exact Or.inr ⟨seed, missing⟩
  · rintro ⟨rfl, ρ, hs, unsafeWord⟩
    have sol := (sat_iff_isSolution ρ).mp ((sat_toCoreFull c ρ _).mpr ((sat_lift c ρ φ).mpr hs))
    have hole (p q : V k × Bool) (seed : (p.1, p.2, u) ∈ configSet c ρ)
        (missing : (q.1, q.2, u) ∉ configSet c ρ)
        (path : Moves c consq (.inl p.1, p.2, u) (.inl q.1, q.2, u)) :
        (extractedInstance c ante consq p q).IsHole u u :=
      (extractedInstance_isHole_iff p q sat unit u u).mpr
        ⟨⟨_, sol, seed⟩, path, fun h => missing (seedClosure_subset sol seed h)⟩
    rcases unsafeWord with ⟨seed, missing⟩ | ⟨seed, missing⟩
    · exact ⟨_, _, hole (x, false) (y, false) seed missing
        (.single (.copyPlus (by simp [splitFull_query])))⟩
    · exact ⟨_, _, hole (y, true) (x, true) seed missing
        (.single (.copyMinus (by simp [splitFull_query])))⟩

/-- Every counterexample word for a plain query has kind `.hole`. -/
theorem plainQuery_certificate_kind {kind : CounterexampleKind}
    (w : CounterexampleWord c ante consq kind) : kind = .hole := by
  obtain ⟨hi, hu⟩ := plainQuery_conditions (c := c) φ x y
  cases w with
  | ofI0 q w forced missing => exact (missing (hi (a := (q.1, q.2, w)) forced)).elim
  | ofU p w live dead => exact ((condU_iff.mp hu) p.1 p.2 w dead live).elim
  | ofHole => rfl

/-- The certificate lengths of a satisfiable plain query are precisely `2 * w.length + 1` as `w`
ranges over unsafe words (the `+ 1` counts the separator). -/
theorem plainQuery_certificate_length_iff (hφ : PlainSatisfiable c φ) (L : ℕ) :
    (∃ kind, ∃ cert : CounterexampleWord c ante consq kind, cert.length = L) ↔
      ∃ w, PlainQueryUnsafe c φ x y w ∧ 2 * w.length + 1 = L := by
  constructor
  · rintro ⟨kind, cert, len⟩
    obtain rfl := plainQuery_certificate_kind φ x y cert
    cases cert with
    | ofHole p q u t _ hh =>
      obtain ⟨rfl, hw⟩ := (plainQuery_isHole_iff φ x y hφ u t).mp ⟨p, q, hh⟩
      exact ⟨u, hw, by simpa only [two_mul, CounterexampleWord.length] using len⟩
  · rintro ⟨w, unsafeWord, len⟩
    obtain ⟨p, q, hh⟩ := (plainQuery_isHole_iff φ x y hφ w w).mpr ⟨rfl, unsafeWord⟩
    exact ⟨_, .ofHole p q w w (plainQuery_conditions φ x y).2 hh, by
      simpa only [CounterexampleWord.length, two_mul] using len⟩

end DeciENSSE
