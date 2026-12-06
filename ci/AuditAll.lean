import GradientKeySection4
import Lemma41
import Truncation
import Hoeffding
import DeletedPath
import Lemma43
import Theorem44
import P1_GreedyPath
import P2_SizeRecurrence
import P3_FiniteFibreCore
import P3_ConditionalFibre
import P5_InsertedRowTail
import P7_TailAggregation
import GoodForks
import TreeDepth
import Dense
import Missing
import NearBall
import Counting
import NearDense
import Optimal
import RowList
import StirlingSum
import FirstsCount
import SmallM
import Asymptotic
import NearTwo
import NearTwoTop
import NearTwoSets
import PairCount
import NearTwoCount
import NearDense2
import Check3
import Mobius
import SmallItems
import Examples
import NumerZero
import PathFork
import PathShape
import PathGreedy
import PathFactor
import PathMobius
import PathRows
import PathDefs
import PathChainBridge
import PathEvent
import PathCells
import PathCoeff
import PathCoeff2
import PathBlocks
import PathRowCount
import PathGroup
import PathWV
import PathFixed
import PathFamily
import PathFormula
import PathPrune
import PathExample
import PathRecurrence
import BkInteger
import StrictFive
import ExactAnalytic
import Table2Small
import Interpolation
import Translation
import MaxLength

/-!
# Axiom audit of every declaration

`ci/check_proofs.py` checks the axioms of the final theorems in `ci/expected_theorems.txt`. This file checks
every constant declared in a module of the project (every root of `lakefile.toml`, imported above):
its transitive axioms (`Lean.collectAxioms`) must be among `propext`, `Classical.choice`, `Quot.sound`. It also
reports axioms declared in the project, `unsafe` constants, `partial` definitions, and the attributes
`implemented_by` and `extern`. The only `partial` definitions allowed are the `_unsafe_rec` helpers that Lean
generates for the code of computable recursive definitions; the kernel rejects a safe declaration that uses one.
An error makes `lake env lean ci/AuditAll.lean` exit with a nonzero code.
-/

open Lean Elab Command

/-- The modules of the project: the roots of `lakefile.toml` (`ci/check_proofs.py` checks that this file
imports every root). -/
def auditModules : List Name :=
  [`GradientKeySection4, `Lemma41, `Truncation, `Hoeffding, `DeletedPath, `Lemma43, `Theorem44,
   `P1_GreedyPath, `P2_SizeRecurrence, `P3_FiniteFibreCore, `P3_ConditionalFibre, `P5_InsertedRowTail,
   `P7_TailAggregation, `GoodForks, `TreeDepth, `Dense, `Missing, `NearBall, `Counting, `NearDense, `Optimal,
   `RowList, `StirlingSum, `FirstsCount, `SmallM, `Asymptotic, `NearTwo, `NearTwoTop, `NearTwoSets,
   `PairCount, `NearTwoCount, `NearDense2, `Check3, `Mobius, `SmallItems, `Examples, `NumerZero,
   `PathFork, `PathShape, `PathGreedy, `PathFactor, `PathMobius, `PathRows, `PathDefs,
   `PathChainBridge, `PathEvent, `PathCells, `PathCoeff, `PathCoeff2, `PathBlocks, `PathRowCount,
   `PathGroup, `PathWV, `PathFixed, `PathFamily, `PathFormula, `PathPrune, `PathExample,
   `PathRecurrence, `BkInteger, `StrictFive, `ExactAnalytic, `Table2Small, `Interpolation,
   `Translation, `MaxLength]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_all_declarations" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  for m in auditModules do
    unless mods.contains m do logError m!"module {m} is not imported"
  let isProject (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => auditModules.contains mods[idx.toNat]!
    | none => false
  let mut nConst : Nat := 0
  let mut nThm : Nat := 0
  let mut nRec : Nat := 0
  let mut problems : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless isProject n do continue
    nConst := nConst + 1
    if ci matches .thmInfo _ then nThm := nThm + 1
    if ci matches .axiomInfo _ then problems := problems.push s!"axiom declared: {n}"
    if ci.isUnsafe then problems := problems.push s!"unsafe constant: {n}"
    if let .defnInfo d := ci then
      if d.safety == .partial then
        if n.toString.endsWith "._unsafe_rec" then nRec := nRec + 1
        else problems := problems.push s!"partial definition: {n}"
    if (Lean.Compiler.implementedByAttr.getParam? env n).isSome then
      problems := problems.push s!"implemented_by: {n}"
    if isExtern env n then problems := problems.push s!"extern: {n}"
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      unless allowedAxioms.contains a do problems := problems.push s!"{n} depends on axiom {a}"
  logInfo m!"audited {toString nConst} constants of {toString auditModules.length} modules \
    ({toString nThm} theorems; {toString nRec} compiler-generated _unsafe_rec helpers)"
  if problems.isEmpty then
    logInfo m!"every audited constant depends only on propext, Classical.choice, Quot.sound"
  else
    logError m!"{toString problems.size} problems:\n{String.intercalate "\n" problems.toList}"

#audit_all_declarations
