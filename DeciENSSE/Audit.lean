import DeciENSSE.Covariant
import DeciENSSE.PlainQuery
import DeciENSSE.NSSE
import DeciENSSE.Subsumption
import DeciENSSE.Counterexamples

/-! # Axiom and computability audit

Elaborating this module audits the public interface. It checks that every listed theorem, decision
procedure, and semantic predicate exists under its expected name and depends only on Lean's
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`), and that every decision
procedure is computable with compiled IR. The check succeeds silently and raises an error on any
violation.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let theorems := [
    ``DeciENSSE.decideExistsEntails_correct, ``DeciENSSE.decideExistsEntailsReg_correct,
    ``DeciENSSE.decideExistsEntailsFin_correct, ``DeciENSSE.decideExistsEntailsTopFree_correct,
    ``DeciENSSE.decideExistsEntailsTopFreeReg_correct,
    ``DeciENSSE.decideExistsEntailsTopFreeFin_correct, ``DeciENSSE.decideExistsEntailsTerm_correct,
    ``DeciENSSE.decideExistsEntailsTermReg_correct, ``DeciENSSE.decideExistsEntailsTermFin_correct,
    ``DeciENSSE.decideExistsEntailsTermTopFree_correct,
    ``DeciENSSE.decideExistsEntailsTermTopFreeReg_correct,
    ``DeciENSSE.decideExistsEntailsTermTopFreeFin_correct, ``DeciENSSE.decideSubsumes_correct,
    ``DeciENSSE.decideSubsumesReg_correct, ``DeciENSSE.decideSubsumesFin_correct,
    ``DeciENSSE.decideSubsumesTopFree_correct, ``DeciENSSE.decideSubsumesTopFreeReg_correct,
    ``DeciENSSE.decideSubsumesTopFreeFin_correct, ``DeciENSSE.decideEntails_correct,
    ``DeciENSSE.decideEntailsReg_correct, ``DeciENSSE.decideEntailsFin_correct,
    ``DeciENSSE.decideEntailsTopFree_correct, ``DeciENSSE.decideEntailsTopFreeReg_correct,
    ``DeciENSSE.decideEntailsTopFreeFin_correct, ``DeciENSSE.decideExistsEntailsCovariant_correct,
    ``DeciENSSE.exists_short_counterexampleWord_binary_covariant,
    ``DeciENSSE.exists_short_counterexampleWord_covariant,
    ``DeciENSSE.exists_short_counterexampleWord_gadget_covariant,
    ``DeciENSSE.exists_short_counterexampleWord, ``DeciENSSE.exists_short_counterexampleWord_gadget,
    ``DeciENSSE.CounterexampleWord.countermodels_in,
    ``DeciENSSE.CounterexampleWord.pinned_countermodels,
    ``DeciENSSE.CounterexampleWord.gadget_countermodels,
    ``DeciENSSE.Core.Mixed.existsEntailsT_iff_conditions,
    ``DeciENSSE.Core.Mixed.existsEntailsT_iff_no_extracted_hole,
    ``DeciENSSE.Core.Mixed.exists_short_extracted_hole, ``DeciENSSE.Core.Mixed.unitBound_le_quartic,
    ``DeciENSSE.Core.Mixed.not_condU_iff_short,
    ``DeciENSSE.Core.Mixed.existsEntailsTReg_iff_existsEntailsT,
    ``DeciENSSE.Core.Mixed.existsEntailsTFin_iff_not_satFin_or,
    ``DeciENSSE.TopFree.existsEntailsTIn_iff_gadget,
    ``DeciENSSE.Flattening.existsEntailsTermIn_iff_flatten, ``DeciENSSE.subsumesIn_iff,
    ``DeciENSSE.subsumesIn_iff_of_not_subset, ``DeciENSSE.nsse_iff_ensse,
    ``DeciENSSE.nsseReg_iff_ensseReg, ``DeciENSSE.nsseFin_iff_ensseFin,
    ``DeciENSSE.plainQuery_certificate_length_iff]
  let definitions := [
    ``DeciENSSE.decideExistsEntails, ``DeciENSSE.decideExistsEntailsReg,
    ``DeciENSSE.decideExistsEntailsFin, ``DeciENSSE.decideExistsEntailsTopFree,
    ``DeciENSSE.decideExistsEntailsTopFreeReg, ``DeciENSSE.decideExistsEntailsTopFreeFin,
    ``DeciENSSE.decideExistsEntailsTerm, ``DeciENSSE.decideExistsEntailsTermReg,
    ``DeciENSSE.decideExistsEntailsTermFin, ``DeciENSSE.decideExistsEntailsTermTopFree,
    ``DeciENSSE.decideExistsEntailsTermTopFreeReg, ``DeciENSSE.decideExistsEntailsTermTopFreeFin,
    ``DeciENSSE.decideSubsumes, ``DeciENSSE.decideSubsumesReg, ``DeciENSSE.decideSubsumesFin,
    ``DeciENSSE.decideSubsumesTopFree, ``DeciENSSE.decideSubsumesTopFreeReg,
    ``DeciENSSE.decideSubsumesTopFreeFin, ``DeciENSSE.decideEntails, ``DeciENSSE.decideEntailsReg,
    ``DeciENSSE.decideEntailsFin, ``DeciENSSE.decideEntailsTopFree,
    ``DeciENSSE.decideEntailsTopFreeReg, ``DeciENSSE.decideEntailsTopFreeFin,
    ``DeciENSSE.decideExistsEntailsCovariant]
  let predicates := [
    ``DeciENSSE.ExistsEntails, ``DeciENSSE.ExistsEntailsReg, ``DeciENSSE.ExistsEntailsFin,
    ``DeciENSSE.ExistsEntailsTopFree, ``DeciENSSE.ExistsEntailsTopFreeReg,
    ``DeciENSSE.ExistsEntailsTopFreeFin]
  for decl in theorems ++ definitions ++ predicates do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on the axiom {ax}"
  for decl in definitions do
    if isNoncomputable env decl || (IR.findEnvDecl env decl).isNone then
      throwError "{decl} is not computable"
