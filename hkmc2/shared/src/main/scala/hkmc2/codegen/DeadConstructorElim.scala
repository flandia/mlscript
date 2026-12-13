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
  
  final def hasWorkToDo: Bool = deadCtors.nonEmpty
  
  final def polyInstIds: Iterator[InstantiationId] = deadCtors.iterator.map(_.instId)
  
end DeadConstructorElimResult


object NoDeadConstructorElim extends DeadConstructorElimResult:
  val deadCtors = Set.empty[ConcreteCtorId]


class DeadConstructorElimSolver(val constraintSolver: FlowConstraintSolver, traceLogger: TraceLogger) extends DeadConstructorElimResult:
  given tl: TraceLogger = traceLogger
  given fState: FlowAnalysis.State = constraintSolver.fState
  given eState: Elaborator.State = constraintSolver.eState
  
  val collector: FlowConstraintsCollector = constraintSolver.collector
  
  val deadCtors =
    
    val allCtorStrats = collector.allRealCtors.filter(_.instantiationId.isDefined)
    
    val liveCtorConcreteIds = allCtorStrats.iterator
      .filter: c =>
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
    FlowAnalysisBasedRewrite.rewriteWith(p, _, eta = false, dpe = false)
