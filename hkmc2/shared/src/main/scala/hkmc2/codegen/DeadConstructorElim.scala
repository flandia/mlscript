package hkmc2
package codegen

import scala.collection.mutable.LinkedHashSet

import hkmc2.utils.*, shorthands.*
import utils.*

import hkmc2.codegen.flowAnalysis.*
import semantics.*


type ConcreteCtorId = ConcreteId[ResultId]


abstract class DeadConstructorElimResult extends FlowAnalysisSolverResult:
  def deadCtors: collection.Set[ConcreteCtorId]
  def deadWrites: collection.Set[ConcreteId[ResultId]]
  
  final def hasWorkToDo: Bool = deadCtors.nonEmpty || deadWrites.nonEmpty
  
  final def polyInstIds: Iterator[InstantiationId] =
    (deadCtors.iterator ++ deadWrites.iterator).map(_.instId)
  
end DeadConstructorElimResult


object NoDeadConstructorElim extends DeadConstructorElimResult:
  val deadCtors = Set.empty[ConcreteCtorId]
  val deadWrites = Set.empty[ConcreteId[ResultId]]


class DeadConstructorElimSolver(val constraintSolver: FlowConstraintSolver, traceLogger: TraceLogger) extends DeadConstructorElimResult:
  given tl: TraceLogger = traceLogger
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  
  val collector: FlowConstraintsCollector = constraintSolver.collector
  
  val deadWrites = LinkedHashSet.from:
    constraintSolver.ctorConssWithSrcs.iterator.collect:
      case w: FieldMut if w.canRewrite && w.canElide => w.concreteId

  val deadCtors =
    
    val allCtorStrats = collector.allRealCtors.filter(_.instantiationId.isDefined)
    
    val liveCtorConcreteIds = allCtorStrats.iterator
      .filter: c =>
        // Even a dead write evaluates its receiver. Replacing an argument of
        // an intervening call by undefined can make its checked return fail.
        !c.canRewrite || !c.canElide || c.dsts.exists(_.isConcreteConsumer)
      .map(_.concreteId)
      .toSet
    
    LinkedHashSet.from:
      allCtorStrats.iterator
        .filterNot(_.ctor.isInstanceOf[ModuleOrObjectSymbol])
        .map(_.concreteId)
        .filterNot(liveCtorConcreteIds)
  end deadCtors
  
  if tl.isTracing then
    tl.log(">>> dead-constructor-elim results >>>")
    for ctorStr <- deadCtors.toSeq.map(_.exprId.getResult.showDbg).sorted do
      tl.log(dbg"eliminable: $ctorStr")
    for target <- deadWrites.iterator.map(_.exprId.nme).toList.sorted do
      tl.log(dbg"eliminable write: $target")
    tl.log("<<< dead-constructor-elim results <<<")
  end if
end DeadConstructorElimSolver


object DeadConstructorElim:
  def apply(p: Program)(using
    cfg: Config,
    tl: TL,
    raise: Raise,
    eState: Elaborator.State,
    symbolPrinter: SymbolPrinter,
  ): Program = cfg.flowBasedOpt.fold(p):
    FlowAnalysisBasedRewrite.rewriteWith(p, Set.empty, _, eta = false, dpe = false)
