package hkmc2
package codegen
package flowAnalysis

import scala.jdk.CollectionConverters.MapHasAsScala
import utils.*
import hkmc2.utils.*, shorthands.*
import hkmc2.Message.MessageContext
import semantics.*
import syntax.Tree
import scala.collection.mutable
import scala.collection.mutable.{Set as MutSet, Map as MutMap, LinkedHashMap, LinkedHashSet}


object FlowAnalysis:
  object TraceScope:
    val NonAffineSyms = "flow-analysis/non-affine"
    val AccumulatorSym = "flow-analysis/accumulator"
    val Effects = "flow-analysis/effects"

  class State(using val eState: Elaborator.State):
    val resultToResultId = new java.util.IdentityHashMap[Result, ResultId].asScala
    private val fieldTargets = new java.util.IdentityHashMap[AssignField, ResultId].asScala
    
    /** This buffer is currently only used internally for logging (`logNonAffineSyms` and `logAccumulatorSyms`) */
    val stratVars = mutable.Buffer.empty[ValVar]

    private def resultIdName(result: Result): Str = result match
      case FunRef(fun, _) => fun.nme
      case Lambda(_, _) => "lambda"
      case Value.SimpleRef(sym) => sym.nme
      case Value.MemberRef(sym, _) => sym.nme
      case Value.This(sym) => sym.nme
      case _ => "result"
  
    extension (instId: InstantiationId)
      def mkFunName(using Elaborator.State): String =
        instId
          .map: i =>
            i.getReferredFun.get.name
          .mkString("_")
      def showInstId(using SymbolPrinter, Raise, ShowCfg): Str =
        if instId.isEmpty then "<root>" else instId.map(_.showRefSite).mkString(".")
    
    extension (resultId: ResultId)
      def getResult = resultId.result
      def getReferredSym: Symbol =
        resultId.getReferredSymOpt.getOrElse(lastWords(s"assumption failed: ${resultId.getResult} is not a SimpleRef, MemberRef, or ThisRef"))
      def getReferredSymOpt: Opt[Symbol] =
        resultId.getResult match
        case Value.SimpleRef(s) => S(s)
        case Value.MemberRef(bms, _) => S(bms)
        case Value.This(sym) => S(sym)
        case e => N
      def getReferredFun(using Elaborator.State): Option[TermSymbol] =
        resultId.getResult match
        case FunRef(f, _) => Some(f)
        case _ => None
      def showRefSite(using SymbolPrinter, Raise, ShowCfg): Str =
        summon[SymbolPrinter].printSymbol(resultId)
    
    extension (id: ConcreteFunId)
      def showConcreteFunId(using SymbolPrinter, Raise, ShowCfg): Str =
        val funStr = id.exprId match
          case (funSym: TermSymbol, whichParamList) => s"${summon[SymbolPrinter].printSymbol(funSym)}#$whichParamList"
          case lamId: ResultId => lamId.showRefSite
        s"$funStr @ ${id.instId.showInstId}"
    
    extension (store: AssignField)
      /** Identify this occurrence of the receiver. Two assignments can share
        * the very same path while writing different fields.
        */
      def targetId: ResultId = fieldTargets.getOrElseUpdate(store,
        ResultId(store.lhs, s"${resultIdName(store.lhs)}.${store.nme.name}"))

    extension (r: Result)
      def uid = resultToResultId.get(r) match
        case None =>
          val id = ResultId(r, resultIdName(r))
          resultToResultId(r) = id
          id
        case Some(id) => id
  
  
  def apply(
    pgrm: Program,
    exposedSymbols: Set[ScopedSymbol],
    mono: Bool,
    nonAffineTracking: Bool,
    accumulatorTracking: Bool,
    logEffects: Bool,
  )(using Config, TraceLogger, Elaborator.State, Raise, SymbolPrinter) =
    given State = new State
    val pre = new FlowPreAnalyzer(pgrm)
    val collector = new FlowConstraintsCollector(
      pre,
      exposedSymbols,
      mono,
      nonAffineTracking,
      accumulatorTracking,
      // Wasm class fields use mutable struct slots, even for @js.plainField.
      noFreeze = config.noFreeze || (config.target is CompilationTarget.Wasm),
    )
    val solver = new FlowConstraintSolver(collector)(collector.globalScope)
    solver.solve()
    solver.log()
    if config.checkInvariants then solver.assertConcrete()
    val tl = summon[TraceLogger]
    if logEffects then tl.scoped(TraceScope.Effects):
      if tl.isTracing then EffectAnalysis.logResults(solver)
    solver
  
  // * FIXME: not all symbols have irDefn; add and look up an irHeader instead
  def hasPureAnnotation(call: Call, whichArgList: Int): Bool = call.fun match
    case Value.SimpleRef(b: BuiltinSymbol) => whichArgList == 0 && b.isPure
    case p => p.targetSymbol.exists:
      case s: TermSymbol => s.irFunDefn match
        case S(fun) => whichArgList < fun.params.size && fun.annotations.exists(_.isInstanceOf[Annot.Pure])
        case N => s.defn.exists: fun =>
          whichArgList < fun.params.size && fun.annotations.exists(_.isInstanceOf[Annot.Pure])
      case _ => false

  def mkTraceLogger(
    cfg: Config.FlowAnalysisConfig,
    prefix: Str,
    sink: DebugSink,
  )(using printer: DebugPrinter): TraceLogger =
    val debug = new DebugContext:
      override protected def forceUids: Bool = printer.showUids
    new TraceLogger(debug, sink, indentWhenDisabled = true, prefix = prefix):
      protected def phaseEnabled(config: Config.Debug): Bool = false
      protected def forceTrace(scope: Opt[Str]): Bool = scope match
        case S(TraceScope.NonAffineSyms) => cfg.logNonAffine
        case S(TraceScope.AccumulatorSym) => cfg.logAccumulator
        case S(TraceScope.Effects) => cfg.logEffects
        case _ => cfg.debug
    
end FlowAnalysis


class ResultId(val result: Result, name: Str)(using eState: Elaborator.State) extends Symbol(using eState):
  def nme: Str = name
  def subst(using SymbolSubst): ResultId = this
  def toLoc: Opt[Loc] = result.toLoc

type InstantiationId = Ls[ResultId]
/** Either the class or the length of a tuple. */
type CtorCls = ClassLikeSymbol | Int
/** Either a selection's symbol or a constant index. */
type SelField = TermSymbol | Int
type FunId = (funSym: TermSymbol, whichParamList: Int) | ResultId
type CallId = (exprId: ResultId, whichArgList: Int)
type OriginId = ResultId | FunId | CallId
type ConcreteFunId = ConcreteId[FunId]


object TrackableField:
  def unapply(s: Select): Opt[Path -> (field: TermSymbol, owner: ClassSymbol)] =
    apply(s.symbol).map(s.qual -> _)

  def apply(symbol: Opt[MemberSymbol]): Opt[(field: TermSymbol, owner: ClassSymbol)] =
    for
      field <- symbol.flatMap(_.asTrm)
      if field.k.isInstanceOf[syntax.ValLike]
      owner <- field.owner.flatMap(_.asCls)
      // External fields can also occur on values with a different representation.
      // For example, tuples have Array.length without an Array constructor in the IR.
      if !owner.defn.exists(Inheritance.isExternal)
    yield (field, owner)

object PossibleTrackableTupleSelect:
  def unapply(s: Result)(using eState: Elaborator.State): Opt[Value.SimpleRef -> Int] =
    s match
    case Call(
      p,
      (Arg(N, ref@Value.SimpleRef(scrut)) :: Arg(N, Value.Lit(Tree.IntLit(n))) :: Nil) :: Nil
    ) if p.targetSymbol.contains(eState.tupleGetSymbol) => S(ref -> n.toInt)
    case _ => N

object TrackableSelect:
  def unapply(s: Result)(using pre: FlowPreAnalyzer, eState: Elaborator.State): Opt[(from: Path, field: SelField, owner: CtorCls)] =
    given fState: FlowAnalysis.State = pre.fState
    s match
    case sel@PossibleTrackableTupleSelect((ref@Value.SimpleRef(scrut)) -> ith) =>
      pre.res.getEnclosingMatchesForSel(sel.uid).find(_._1.getReferredSymOpt.contains(scrut)).flatMap:
        case (_, Some(tupSize: Int)) => S(ref, ith, tupSize)
        case _ => N
    case TrackableField(qual, field -> owner) =>
      Some((qual, field, owner))
    case _ => N

object MemberRefTo:
  def unapply(p: Path): Opt[(targetSymbol: DefinitionSymbol[?], selectedFrom: Opt[Path])] =
    p.targetSymbol.map: target =>
      target -> p.match
        case Select(qual, _) => S(qual)
        case DynSelect(qual, _, DynSelectKind.Member(_)) => S(qual)
        case SuperSelect(qual, _, _) => S(qual)
        case _ => N

private def parentClass(definition: ClsLikeDefn): Opt[ClassSymbol] =
  definition.parentPath.flatMap(_.targetSymbol).flatMap(_.asCls)

object CtorProducer:
  /** Extract the constructor, its argument lists and any qualifier evaluated
    * before the arguments. Keep list boundaries to detect partial applications.
    */
  def unapply(r: Result)(using Elaborator.State): Opt[(ctorCls: CtorCls, argss: Ls[Ls[Arg]], selectedFrom: Opt[Path])] =
    r match
    case Instantiate(_, MemberRefTo(cls: ClassSymbol, qual), argss) => S(cls, argss, qual)
    case Call(MemberRefTo(cls: ClassCtorSymbol, qual), argss) => S(cls.associatedCls, argss, qual)
    case MemberRefTo(ctor: ModuleOrObjectSymbol, qual) => S(ctor, Nil, qual)
    case Tuple(_, args) => S(args.size, args :: Nil, N)
    case _ => N

object FunRef:
  def unapply(s: Path)(using Elaborator.State): Option[TermSymbol -> Opt[Path]] = s match
    case MemberRefTo(tSym: TermSymbol, qual)
      if (tSym.k is syntax.Fun) && tSym.owner.forall(_.asMod.isDefined) => S(tSym -> qual)
    case _ => N


sealed trait Strat

sealed trait ProdStrat[Var <: Strat] extends Strat
sealed trait ConsStrat[Var <: Strat] extends Strat

final case class Constraint[Var <: Strat](prod: ProdStrat[Var], cons: ConsStrat[Var])

/** A flow variable in the subtyping graph for flow `Self` (value flow or effect flow). */
sealed abstract class StratVar[Self <: Strat](
  val name: Str,
  val sourceSymbol: Opt[Symbol],
  val generatedForFun: Opt[TermSymbol],
)(using eState: Elaborator.State)
  extends Symbol(using eState) with ProdStrat[Self] with ConsStrat[Self]:
  def nme: Str = name
  def subst(using SymbolSubst): this.type = this
  def toLoc: Opt[Loc] = sourceSymbol.flatMap(_.toLoc)
  // Bounds belong to this analysis-local variable and are populated by FlowConstraintSolver.
  val upperBounds: mutable.Set[ConsStrat[Self]] = LinkedHashSet.empty
  val lowerBounds: mutable.Set[ProdStrat[Self]] = LinkedHashSet.empty

object StratVar:
  private[flowAnalysis] def formatName(nme: String, defaultName: String, generatedForFun: Opt[TermSymbol]): Str =
    val ownName = if nme.isEmpty then defaultName else nme
    generatedForFun.fold(ownName)(fun => s"${ownName}_for_${fun.nme}")

final case class VarBinding[Var <: Strat](external: StratVar[Var], proxy: StratVar[Var])

/** A strategy tied to an IR site and its path through the enclosing instantiations.
 *  The path starts empty at the top level. While solving an SCC, its own sites have no
 *  path yet and instances of callees already carry the suffix inside the SCC.
 */
sealed trait StratWithOrigin[A <: OriginId]:
  def exprId: A
  def instantiationId: Opt[InstantiationId]
  def concreteId: ConcreteId[A] = ConcreteId(exprId, instantiationId.get)

  /** The rewriter can copy a function at each reference. A class has a single constructor,
    * so no rewrite below a constructor call can depend on which allocation we analyzed.
    * This includes copies of helpers reached through that constructor.
    */
  def canRewrite(using FlowAnalysis.State, Elaborator.State): Bool =
    instantiationId.exists(_.forall(_.getReferredFun.isDefined))

case class ConcreteId[A <: OriginId](exprId: A, instId: InstantiationId):
  def pp(using FlowAnalysis.State): Str = exprId match
    case (sym: TermSymbol, idx: Int) => s"${sym.nme}#$idx"
    case (r: ResultId, idx: Int) => s"${r.getResult}#$idx"
    case r: ResultId => s"${r.getResult}"


// * Value Flow

type ValProd = ProdStrat[ValVar]
type ValCons = ConsStrat[ValVar]

extension (c: ValCons)
  /** Whether this consumer observes the value at runtime and therefore keeps it live,
    * as opposed to a flow variable or an analysis-only marker.
    */
  def isConcreteConsumer: Bool = c match
    case _: FunCons | _: CtorCons | UnknownCons => true
    case _: ValVar | NonAffine | Accumulator | _: IntoParam | _: PossibleAccumulator | _: Reach => false

final class ValVar(name: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using fState: FlowAnalysis.State)
  extends StratVar[ValVar](name, sourceSymbol, generatedForFun)(using fState.eState):
  fState.stratVars += this
  lazy val asIntoParam = new ValVar.IntoParamImpl(this)
  lazy val asPossibleAccumulator = new ValVar.PossibleAccumulatorImpl(this)

object ValVar:
  final class IntoParamImpl private[ValVar] (val s: ValVar) extends ValCons:
    override def toString(): String = s"IntoParam($s)"
  final class PossibleAccumulatorImpl private[ValVar] (val s: ValVar) extends ValCons:
    override def toString(): String = s"PossibleAccumulator($s)"
  

  def fresh(nme: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using FlowAnalysis.State): ValVar =
    new ValVar(StratVar.formatName(nme, "$stratvar", generatedForFun), sourceSymbol, generatedForFun)

type IntoParam = ValVar.IntoParamImpl
type PossibleAccumulator = ValVar.PossibleAccumulatorImpl

// strategies for constraint endpoints that do not represent real producer/consumer
// but mark some properties (unknown, non-affine, etc.) of the corresponding upper/lower bounds.
sealed trait MarkerProdStrat extends ValProd
sealed trait MarkerConsStrat extends ValCons

case object UnknownProd extends MarkerProdStrat

case object UnknownCons extends MarkerConsStrat
case object NonAffine extends MarkerConsStrat
case object Accumulator extends MarkerConsStrat

/** A constructor-consuming IR site (such as a destructuring match or field access) that records
 *  every [[Ctor]] or [[MarkerProdStrat]] flowing into it in [[srcs]].
 */
sealed trait CtorCons extends ValCons with StratWithOrigin[ResultId]:
  val srcs: mutable.Set[Ctor | MarkerProdStrat] = MutSet.empty

class FunProd(
  val exprId: FunId,
  val instantiationId: Opt[InstantiationId]
)(
  // Each parameter receives argument flows and also supplies the values
  // that reachability follows in the opposite direction.
  val params: Ls[ValVar],
  /** The number of leading `params` that are not optional (see `LoweredParamList.paramCountLB`). */
  val requiredParamCount: Int,
  val restParam: Opt[ValVar],
  val res: ValProd,
  val capturedVarUpperbound: ValVar,
  val effect: OptEffVar,
) extends ValProd with StratWithOrigin[FunId]:
  def paramInfo: (Int, Int, Bool) = (params.size, requiredParamCount, restParam.isDefined)
  val dsts: mutable.Set[FunCons | MarkerConsStrat] = MutSet.empty
  override def toString(): String =
    s"(${params.map(_.toString()).mkString(", ")}) -> ${res.toString()}"

/** A field starts with its initializer's value. A mutable slot additionally
  * collects all later assignments. Keep the initializer as a direct edge so
  * accumulator tracking can still recognize a forwarded argument.
  */
final case class CtorField(name: SelField, initial: ValProd, slot: Opt[MutableField]):
  def values: Iterator[ValProd] =
    Iterator.single(initial) ++ slot.iterator.map(_.assigned)

/** One slot per field of each allocation. A read can observe a write in either
  * constraint order. Readers subscribe to `readEffect`, which writers populate,
  * and writers subscribe to `writeEffect`, which readers populate. An escape
  * does both. This leaves a never-written read or an unobservable write pure.
  */
final class MutableField(val assigned: ValVar, val readEffect: EffVar, val writeEffect: EffVar)


/** The fields of an allocation receive the values stored by its initializer, including
  * any inherited fields. `argumentFields` lists directly forwarded arguments in
  * argument order. Fusion requires a field for each argument it will pass on.
  */
class Ctor(
  val exprId: ResultId,
  val instantiationId: Opt[InstantiationId]
)(
  val ctor: CtorCls,
  val fields: Ls[CtorField],
  val argumentFields: Ls[SelField],
  val effect: OptEffVar,
  val mayAbort: Bool,
) extends ValProd with StratWithOrigin[ResultId]:
  val dsts: mutable.Set[CtorCons | MarkerConsStrat] = MutSet.empty
  def lookupField(name: SelField): Opt[CtorField] = fields.find(_.name === name)

  def canElide: Bool = !mayAbort && EffectAnalysis.summarize(effect) == EffectSummary.Pure
  override def toString(): String =
    s"$ctor(${fields.iterator.map(f => f.name -> f.initial).mkString(", ")})"


class FunCons(
  val exprId: CallId,
  val instantiationId: Opt[InstantiationId],
)(
  val params: Ls[ValProd],
  // Calling an unknown function in o.f() also passes o as the JS receiver.
  val receiver: Opt[ValProd],
  val res: ValCons,
  val effect: OptEffVar,
) extends ValCons with StratWithOrigin[CallId]:
  val srcs: mutable.Set[FunProd | MarkerProdStrat] = MutSet.empty
  override def toString(): String =
    s"(${params.map(_.toString()).mkString(", ")}) -> ${res.toString()}"

sealed abstract class FieldAccess(
  val exprId: ResultId,
  val instantiationId: Opt[InstantiationId],
  val field: SelField,
  val owner: CtorCls,
  val effect: OptEffVar,
) extends CtorCons

class FieldSel(exprId: ResultId, instantiationId: Opt[InstantiationId])(
  field: SelField,
  owner: CtorCls,
  val consVar: ValVar,
  effect: OptEffVar,
) extends FieldAccess(exprId, instantiationId, field, owner, effect)

class FieldMut(exprId: ResultId, instantiationId: Opt[InstantiationId])(
  field: SelField,
  owner: CtorCls,
  val value: ValProd,
  effect: OptEffVar,
) extends FieldAccess(exprId, instantiationId, field, owner, effect):
  /** Dropping the store preserves evaluation of both operands. Every possible
    * target must admit the write and have no readers, including opaque ones.
    * Consult the slot even when the enclosing context discards effects.
    */
  def canElide: Bool = srcs.nonEmpty && srcs.forall:
    case c: Ctor => c.lookupField(field).flatMap(_.slot).exists: slot =>
      EffectAnalysis.summarize(slot.writeEffect) == EffectSummary.Pure
    case _: MarkerProdStrat => false

class Dtor(
  val exprId: ResultId,
  val instantiationId: Opt[InstantiationId]
) extends CtorCons


// * Effect Flow

type EffProd = ProdStrat[EffVar]
type EffCons = ConsStrat[EffVar]

final class EffVar(name: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using Elaborator.State)
  extends StratVar[EffVar](name, sourceSymbol, generatedForFun)

object EffVar:
  def fresh(nme: Str, sourceSymbol: Opt[Symbol], generatedForFun: Opt[TermSymbol])(using fState: FlowAnalysis.State): EffVar =
    new EffVar(StratVar.formatName(nme, "$effvar", generatedForFun), sourceSymbol, generatedForFun)(using fState.eState)

/** [[NoEffVar]] marks the absence of an allocated [[EffVar]] (an unboxed `None`).
 *  In producer positions it denotes a pure entity (no effects produced); in consumer
 *  positions (e.g., top-level code or `@pure` sites) it discards incoming effects.
 */
case object NoEffVar

/** Optional [[EffVar]] ([[NoEffVar]] avoids allocating an [[EffVar]] and its bound sets). */
type OptEffVar = EffVar | NoEffVar.type

extension (effect: OptEffVar)
  inline def fold[A](inline ifNone: => A)(inline f: EffVar => A): A = effect match
    case NoEffVar => ifNone
    case variable: EffVar => f(variable)

  inline def map(inline f: EffVar => EffVar): OptEffVar =
    effect.fold[OptEffVar](NoEffVar)(f)

  inline def foreach(inline f: EffVar => Unit): Unit =
    effect.fold(())(f)

/** Concrete effect atoms that can appear as lower bounds of an [[EffVar]]. */
sealed trait EffectAtom extends EffProd

/** A potentially observable effect, including a call to unknown code. */
case object UnsafeEta extends EffectAtom

/** The assigned-value variable identifies a field across all its reads and writes.
  * Copying a scheme gives each local allocation fresh identities, while accesses
  * to a captured allocation still refer to its original slots.
  */
sealed trait FieldEffect extends EffectAtom:
  def field: ValVar

final case class FieldSelEff(field: ValVar) extends FieldEffect
final case class FieldMutEff(field: ValVar) extends FieldEffect

/** Collect the state a function can observe through one of its inputs.
  * Follow what a value supplies in positive position and what it accepts in
  * negative position. Only positive occurrences contribute field identities.
  */
final case class Reach(reachable: EffVar, positive: Bool) extends ValCons:
  def flip: Reach = copy(positive = !positive)

/** Expose a body's field effects to its callers only when the function can
  * reach that slot through its parameters or captures. A fresh cell may leave
  * through the result without making the allocation itself observable.
  *
  * Both inputs feed the same consumer. Whenever either set grows, their
  * lower bounds hold everything needed to check the affected slot.
  */
final case class EffectMask(body: EffVar, reachable: EffVar, latent: EffVar) extends EffCons:
  def map(f: EffVar => EffVar): EffectMask = EffectMask(f(body), f(reachable), f(latent))


/** A solved strategy graph rooted at a strategy variable, reusable through
 *  polymorphic instantiation (see `Instantiator`).
 * 
 *  In practice, this is for instantiating a function producer ([[FunProd]]),
 *  corresponding to function's polymorphic splitting. But [[StratScheme]]
 *  itself is general enough to represent a scheme for arbitrary strategies.
 *  
 *  Whenever in the scheme there is an (reference to an) external strategy
 *  variable that is not part of the scheme (e.g., a captured variable), the
 *  collector creates a proxy of that external strategy variable and uses it in
 *  place of the external strategy variable in [[strategies]] and the mapping is
 *  in [[environment]]. During instantiation, the collector replaces the proxy
 *  with the strategy variable for the current scope in appropriate bounds of
 *  the instantiated variables.
 * 
 *  @param s The "root" strategy variable that instantiation instantiates and
 *    returns.
 *  @param strategies The (solved) strategies, containing strategy variables,
 *    producers, or consumers, that need to be duplicated on instantiation.
 *  @param environment A list of environment entries (external strategy variable
 *    -> internal strategy variable).
 */
class StratScheme(
  val s: ValVar,
  val strategies: Ls[Strat],
  val environment: Ls[VarBinding[?]],
)

class FlowPreAnalyzer(val pgrm: Program)(using
  val tl: TraceLogger,
  val eState: Elaborator.State,
  val fState: FlowAnalysis.State,
  val raise: Raise,
  val symbolPrinter: SymbolPrinter
) extends BlockTraverser:
  val traceSymbolPrinter = SymbolPrinter(symbolPrinter.dbgScp.nest)
  
  // Records the local definitions and captured variables of the current
  // function, lambda or constructor.
  // This tracking of captured variables is needed for propagating non-affine
  // information through FunProds and for masking effects at function boundaries.
  private case class CaptureTrackingInfo(
    locallyDefined: MutSet[Symbol],
    captured: LinkedHashSet[Symbol]
  ):
    // Scoped binds a local function by its block member. A reference uses
    // the term symbol, including forward references before its Define.
    def defines(sym: Symbol): Bool = locallyDefined(sym) || sym.asBlkMember.exists(locallyDefined)
  private var currentCaptureInfo: Opt[CaptureTrackingInfo] = N
  private var currentAffinityCount = res.affinityCounts
  
  
  ctxTracker.inTopLvl:
    applyBlock(pgrm.main)
  
  object res:
    val primitiveStratVar = ValVar.fresh("unknown", N, N)
    val definedClasses = MutSet.empty[ClassSymbol]
    val rootFunDefns = LinkedHashMap.empty[TermSymbol, FunDefn]
    val rootValDefns = LinkedHashMap.empty[TermSymbol, ValDefn]
    val funSymToFunDefn = MutMap.empty[TermSymbol, FunDefn]
    val matchScrutToMatchBlock = MutMap.empty[ResultId, Match]
    val unstableScrutinees = MutSet.empty[LocalVarSymbol]
    val labelSymToLabelBlk = MutMap.empty[Symbol, Label]
    val matchScrutToCtxOfMatch = MutMap.empty[ResultId, Ls[InCtx]]
    val labelSymToCtxOfLabel = MutMap.empty[Symbol, Ls[InCtx]]
    val selToCtxOfSel = MutMap.empty[ResultId, Ls[InCtx]]
    val modSymToBms = MutMap.empty[Symbol, BlockMemberSymbol]
    val generatedVars = LinkedHashMap.empty[Symbol, ValVar] // TODO: tighten `Symbol` type!
    val generatedEffects = LinkedHashMap.empty[Symbol, OptEffVar] // TODO: tighten `Symbol` type! // TODO: populate for getters!
    val capturedVars = LinkedHashMap.empty[FunId | ClassSymbol, LinkedHashSet[Symbol]]

    /** Visit the free values available on entry to a function. A named helper
      * or constructor can use an outer cell on our behalf. Follow its free
      * values transitively. Its parameter may receive a fresh cell from us,
      * so including the helper's entire function type would expose that cell.
      */
    def foreachCapture(fun: FunId)(f: Symbol => Unit): Unit =
      val visited = MutSet.empty[Symbol]
      def visit(owner: FunId | ClassSymbol): Unit =
        for sym <- capturedVars.getOrElse(owner, Nil) if visited.add(sym) do sym match
          case t: TermSymbol if rootFunDefns.contains(t) => visit((t, 0))
          case cls: ClassSymbol =>
            visit(cls)
            f(cls) // A closure inside the initializer can also capture this.
          case v => f(v)
      visit(fun)

    val affinityCounts = MutMap.empty[Symbol, Int].withDefaultValue(0)
    def getEnclosingMatchesForSel(selExprId: ResultId) =
      selToCtxOfSel.get(selExprId).fold(Iterator.empty):
        _.iterator
        .collect:
          case InCtx.MtchBody(m, cse) => m.scrut.uid -> cse
    lazy val nonAffineSyms: Set[Symbol] = affinityCounts
      .iterator
      .collect:
        case (sym, n) if n > 1 => sym
      .filterNot:
        case ts: TermSymbol => rootFunDefns.contains(ts)
        case _ => false
      .toSet

  end res
  
  enum InCtx:
    case TopLvl()
    case Mod(mod: ClsLikeBody)
    case ModCtor(mod: ClsLikeBody)
    case Cls(cls: ClsLikeDefn)
    case ClsPreCtor(cls: ClsLikeDefn)
    case ClsCtor(cls: ClsLikeDefn)
    case Fn(f: FunDefn)
    case Lam(lam: Lambda)
    case LblBody(l: Label)
    case MtchBody(m: Match, cse: Opt[CtorCls])
    case BegnBody(b: Begin)
    case Scped(s: Scoped)
  
  private object ctxTracker:
    private var ctx: Ls[InCtx] = Nil
    private def isTopLvlLikeFunCtx(ctx0: Ls[InCtx]): Boolean =
      ctx0.forall:
        case InCtx.TopLvl() => true
        case InCtx.Mod(_) => true
        case InCtx.ModCtor(_) => true
        case InCtx.BegnBody(_) => true
        case InCtx.Scped(_) => true
        case _ => false
  
    def getAllCtx = ctx
    def isTopLvlLikeModuleCtx: Boolean =
      ctx.forall:
        case InCtx.TopLvl() => true
        case InCtx.BegnBody(_) => true
        case InCtx.Scped(_) => true
        case _ => false
    def registerStratVar(sym: Symbol, nme: String): Unit =
      val currentRootFun = ctx.tails.collectFirst:
        case InCtx.Fn(fun) :: tl if isTopLvlLikeFunCtx(tl) => fun.dSym
      res.generatedVars.getOrElseUpdate(sym, ValVar.fresh(nme, S(sym), currentRootFun))
    
    private inline def withCtx(newCtx: InCtx)(inline body: => Any)(after: => Unit = ()): Unit =
      ctx = newCtx :: ctx
      body
      ctx = ctx.tail
      after
    
    inline def inMod(mod: ClsLikeBody)(inline body: => Any) =
      withCtx(InCtx.Mod(mod))(body)()
    
    inline def inFun(fun: FunDefn)(inline body: => Any) =
      // each param list is a closure over the params of the lists before it
      def withParamListCaptureInfo(paramLists: Iterator[(LoweredParamList, Int)]): Unit = paramLists.nextOption() match
        case N => body
        case S((pl, whichParamList)) =>
          val locallyDefined = MutSet.from[Symbol](pl.paramSyms)
          locallyDefined += fun.sym
          locallyDefined += fun.dSym
          withCaptureInfo((fun.dSym, whichParamList), locallyDefined):
            withParamListCaptureInfo(paramLists)
      withCtx(InCtx.Fn(fun))(withParamListCaptureInfo(fun.params.iterator.zipWithIndex)):
        res.funSymToFunDefn(fun.dSym) = fun
        if isTopLvlLikeFunCtx(ctx) then
          res.rootFunDefns.addOne(fun.dSym -> fun)
    
    inline def inLabelBody(label: Label)(inline body: => Any) =
      withCtx(InCtx.LblBody(label))(body):
        res.labelSymToLabelBlk.addOne(label.label -> label)
        res.labelSymToCtxOfLabel.addOne(label.label -> ctx)
    
    inline def inMatchBody(m: Match, cse: Opt[CtorCls])(inline body: => Any): Unit =
      withCtx(InCtx.MtchBody(m, cse))(body):
        res.matchScrutToMatchBlock.addOne(m.scrut.uid -> m)
        res.matchScrutToCtxOfMatch.addOne(m.scrut.uid -> ctx)
    
    // A mutable temporary can still denote the same value throughout
    // a match. A store in the arm or a capture that can outlive the test
    // invalidates that guarantee. Stop at the binding of the local.
    def recordAccess(sym: LocalVarSymbol, write: Bool): Unit =
      if sym.mut && !res.unstableScrutinees(sym) then
        val captured = ctx.collectFirst:
          case InCtx.Scped(scope) if scope.syms.contains(sym) => false
          case _: InCtx.Fn | _: InCtx.Lam | _: InCtx.Cls | _: InCtx.Mod => true
        if captured.contains(true) || write && isEnclosingMatchScrutSym(sym) then
          res.unstableScrutinees += sym

    def isEnclosingMatchScrutSym(sym: Symbol): Boolean =
      ctx.exists:
        case InCtx.MtchBody(m, _) => m.scrut match
          case Value.SimpleRef(s) => s is sym
          case Value.MemberRef(bms, disamb) => disamb is sym
          case _ => false
        case _ => false
    
    inline def inBeginBody(begin: Begin)(inline body: => Any) =
      withCtx(InCtx.BegnBody(begin))(body)()
    
    inline def inScoped(scpd: Scoped)(inline body: => Any) =
      withCtx(InCtx.Scped(scpd))(body)()
    
    inline def inLam(lam: Lambda)(inline body: => Any) =
      val locallyDefined = MutSet.empty[Symbol]
      lam.params.paramSyms.foreach(locallyDefined += _)
      withCtx(InCtx.Lam(lam))(withCaptureInfo(lam.uid, locallyDefined)(body))()
    
    inline def inTopLvl(inline body: => Any) =
      assert(ctx.isEmpty)
      withCtx(InCtx.TopLvl())(body):
        assert(ctx.isEmpty)
    
    inline def inModCtor(mod: ClsLikeBody)(inline body: => Any) =
      assert(ctx.head.matches{ case _: InCtx.Mod => true })
      withCtx(InCtx.ModCtor(mod))(body):
        assert(ctx.head.matches{ case _: InCtx.Mod => true })
    
    inline def inCls(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.Cls(cls))(body)()
    
    inline def inClsPreCtor(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.ClsPreCtor(cls))(body)()
    
    inline def inClsCtor(cls: ClsLikeDefn)(inline body: => Any) =
      withCtx(InCtx.ClsCtor(cls))(body)()
  
  end ctxTracker
  
  private def recordAffinityUse(s: LocalVarSymbol | TermSymbol): Unit =
    s match
    case _: ClassCtorSymbol => ()
    case _ => currentAffinityCount(s) += 1
  
  private def recordRefInCaptures(sym: Symbol): Unit =
    currentCaptureInfo.foreach: info =>
      if !info.defines(sym) then info.captured += sym

  private def withCaptureInfo(owner: FunId | ClassSymbol, locallyDefined: MutSet[Symbol])(body: => Any): Unit =
    val outerCapInfo = currentCaptureInfo
    val newCapInfo = CaptureTrackingInfo(locallyDefined, LinkedHashSet.empty)
    currentCaptureInfo = S(newCapInfo)
    body
    currentCaptureInfo = outerCapInfo
    outerCapInfo.foreach: outer =>
      outer.captured ++= newCapInfo.captured.iterator.filterNot(outer.defines)
    res.capturedVars(owner) = newCapInfo.captured
  
  override def applyBlock(b: Block): Unit = b match
    case scpd@Scoped(syms, body) =>
      for s <- syms do
        s match
        case s: BlockMemberSymbol => ()
        case _ => ctxTracker.registerStratVar(s, s.nme)
      currentCaptureInfo.foreach(_.locallyDefined ++= syms)
      ctxTracker.inScoped(scpd):
        applyBlock(body)
      currentCaptureInfo.foreach(_.locallyDefined --= syms)
    case m@Match(scrut, arms, dflt, rest) =>
      applyPath(scrut)
      val outerAffinityCount = currentAffinityCount
      val mergedBranchUsage = MutMap.empty[Symbol, Int].withDefaultValue(0)
      for (cse, body) <- arms do
        val cseCls = cse match
          case Case.Cls(cls, _) => S(cls)
          case Case.Tup(n, false) => S(n)
          case _ => N
        currentAffinityCount = MutMap.empty[Symbol, Int].withDefaultValue(0)
        ctxTracker.inMatchBody(m, cseCls):
          applyBlock(body)
        for (sym, n) <- currentAffinityCount do
          mergedBranchUsage(sym) = mergedBranchUsage(sym).max(n)
        currentAffinityCount = outerAffinityCount
      for dft <- dflt do
        currentAffinityCount = MutMap.empty[Symbol, Int].withDefaultValue(0)
        ctxTracker.inMatchBody(m, N):
          applyBlock(dft)
        for (sym, n) <- currentAffinityCount do
          mergedBranchUsage(sym) = mergedBranchUsage(sym).max(n)
        currentAffinityCount = outerAffinityCount
      for (sym, n) <- mergedBranchUsage do
        currentAffinityCount(sym) = currentAffinityCount(sym) + n
      applyBlock(rest)
    case Return(res) => applyResult(res)
    case lbl@Label(label, loop, body, rest) =>
      ctxTracker.inLabelBody(lbl):
        applyBlock(body)
      applyBlock(rest)
    case bgn@Begin(sub, rest) =>
      ctxTracker.inBeginBody(bgn):
        applyBlock(sub)
      applyBlock(rest)
    case Assign(lhs, rhs, rest) =>
      lhs match
        case l: LocalVarSymbol =>
          ctxTracker.recordAccess(l, write = true)
          recordRefInCaptures(l)
        case _ => ()
      applyResult(rhs)
      applyBlock(rest)
    case Define(defn, rest) =>
      applyDefn(defn)
      applyBlock(rest)
    case Throw(exc, _) => applyResult(exc)
    case Break(label) => ()
    case Continue(label) => ()
    case TryBlock(sub, finallyDo, rest) =>
      applyBlock(sub)
      applyBlock(finallyDo)
      applyBlock(rest)
    case AssignField(lhs, nme, rhs, rest) =>
      applyPath(lhs)
      applyResult(rhs)
      applyBlock(rest)
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      applyPath(lhs)
      applyPath(fld)
      applyResult(rhs)
      applyBlock(rest)
    case End(_) => ()
    case Unreachable(_) => ()
  
  override def applyResult(r: Result): Unit = r match
    case tupSel@PossibleTrackableTupleSelect(ref, _) =>
      res.selToCtxOfSel.addOne(tupSel.uid -> ctxTracker.getAllCtx)
      applyValueSimpleRef(ref, recordAffinity = false)
    case _ =>
      r match
        case CtorProducer(cls: ClassSymbol, _, _) => recordRefInCaptures(cls)
        case _ => ()
      super.applyResult(r)
  
  private def applyValueSimpleRef(v: Value.SimpleRef, recordAffinity: Bool) =
    v.sym match
    case s: LocalVarSymbol =>
      ctxTracker.recordAccess(s, write = false)
      recordRefInCaptures(s)
      if recordAffinity then recordAffinityUse(s)
    case _ => ()

  private def applyValueMemberRef(v: Value.MemberRef, recordAffinity: Bool) =
    val Value.MemberRef(_, disamb) = v
    disamb match
    case s: TermSymbol =>
      if !s.isInstanceOf[ClassCtorSymbol] then recordRefInCaptures(s)
      if recordAffinity then recordAffinityUse(s)
    case _ => ()
  
  override def applyPath(p: Path): Unit = p match
    case p@TrackableField(qual, _ -> _) =>
      res.selToCtxOfSel.addOne(p.uid -> ctxTracker.getAllCtx)
      qual match
      case v@Value.SimpleRef(l)
        if ctxTracker.isEnclosingMatchScrutSym(l) =>
          applyValueSimpleRef(v, recordAffinity = false)
      case v@Value.MemberRef(bms, disamb)
        if ctxTracker.isEnclosingMatchScrutSym(disamb) =>
          applyValueMemberRef(v, recordAffinity = false)
      case _ => applyPath(qual)
    case p: (Select | SuperSelect | DynSelect) =>
      p match
        case FunRef(f, _) => recordRefInCaptures(f)
        case _ => ()
      super.applyPath(p)
    case c: Cast => applyResult(c.value)
    case v: Value => applyValue(v)
  
  override def applyValue(v: Value): Unit = v match
    case v@Value.SimpleRef(l) => applyValueSimpleRef(v, recordAffinity = true)
    case v@Value.MemberRef(_, _) => applyValueMemberRef(v, recordAffinity = true)
    case Value.This(sym) => recordRefInCaptures(sym)
    case Value.Lit(lit) => ()
  
  override def applyFunDefn(fun: FunDefn): Unit =
    ctxTracker.inFun(fun):
      ctxTracker.registerStratVar(fun.dSym, fun.sym.nme)
      currentCaptureInfo.foreach(_.locallyDefined += fun.dSym)
      fun.params.foreach(applyParamList)
      applyBlock(fun.body)
  
  override def applyLam(lam: Lambda): Unit =
    ctxTracker.inLam(lam):
      applyParamList(lam.params)
      applyBlock(lam.body)
  
  override def applyValDefn(defn: ValDefn): Unit =
    ctxTracker.registerStratVar(defn.tsym, defn.tsym.nme)
    if ctxTracker.isTopLvlLikeModuleCtx then
      res.rootValDefns.addOne(defn.tsym -> defn)
    currentCaptureInfo.foreach(_.locallyDefined += defn.tsym)
    applyPath(defn.rhs)
  
  override def applyParamList(pl: LoweredParamList): Unit =
    pl.allParams.foreach(p => ctxTracker.registerStratVar(p.sym, p.sym.nme))
  
  override def applyArg(arg: Arg): Unit =
    applyPath(arg.value)
  
  override def applyDefn(defn: Defn): Unit = defn match
    case defn: FunDefn => applyFunDefn(defn)
    case defn: ValDefn => applyValDefn(defn)
    case cls: ClsLikeDefn =>
      cls.isym.asCls.foreach(res.definedClasses += _)
      cls.parentPath.foreach(applyPath)
      cls.methodKeys.valuesIterator.foreach(applyPath)
      cls.companion.foreach(_.methodKeys.valuesIterator.foreach(applyPath))
      ctxTracker.inCls(cls):
        cls.paramsOpt.foreach(applyParamList)
        cls.auxParams.foreach(applyParamList)
        cls.privateFields.foreach(tsym => ctxTracker.registerStratVar(tsym, tsym.nme))
        cls.publicFields.foreach: (_, tsym) =>
          ctxTracker.registerStratVar(tsym, tsym.nme)
        cls.methods.foreach(applyFunDefn)
        def visitConstructor(): Unit =
          ctxTracker.inClsPreCtor(cls):
            applyBlock(cls.preCtor)
          ctxTracker.inClsCtor(cls):
            applyBlock(cls.ctor)
        cls.isym match
          case owner: ClassSymbol =>
            val locals = MutSet[Symbol](owner, cls.sym)
            cls.paramsOpt.foreach(ps => locals ++= ps.paramSyms)
            cls.auxParams.foreach(ps => locals ++= ps.paramSyms)
            locals ++= cls.privateFields
            cls.publicFields.foreach((_, field) => locals += field)
            withCaptureInfo(owner, locals):
              parentClass(cls).foreach(recordRefInCaptures)
              visitConstructor()
          case _ => visitConstructor()
      for b: ClsLikeBody <- cls.companion do
        if ctxTracker.isTopLvlLikeModuleCtx then
          res.modSymToBms(b.isym) = cls.sym
        ctxTracker.inMod(b):
          b.privateFields.foreach(tsym => ctxTracker.registerStratVar(tsym, tsym.nme))
          b.publicFields.foreach: (_, tsym) =>
            ctxTracker.registerStratVar(tsym, tsym.nme)
          b.methods.foreach(applyFunDefn)
          ctxTracker.inModCtor(b):
            applyBlock(b.ctor)
      
  override def applyCompanionModule(b: ClsLikeBody): Unit =
    lastWords("handled inline in `applyDefn`")
  
end FlowPreAnalyzer

class FlowConstraintsCollector(
  val preAnalyzer: FlowPreAnalyzer,
  exposedSymbols: Set[ScopedSymbol],
  val mono: Bool,
  val nonAffineTracking: Bool,
  val accumulatorTracking: Bool,
  noFreeze: Bool,
):
  given FlowPreAnalyzer = preAnalyzer
  given Raise = preAnalyzer.raise
  given fState: FlowAnalysis.State = preAnalyzer.fState
  given eState: Elaborator.State = preAnalyzer.eState
  given tl: TraceLogger = preAnalyzer.tl
  
  
  private case class Ctx(
    result: ValCons,
    fun: Opt[FunCtx],
    suppressEffect: Bool, // e.g., if @pure
  ):
    def currentEffect: OptEffVar =
      if suppressEffect then NoEffVar else fun.fold[OptEffVar](NoEffVar)(_.effect)
  
  private case class FunCtx(
    effect: OptEffVar,
    paramLists: Ls[LoweredParamList],
  ):
    def isOwnParam(sym: Symbol): Bool =
      paramLists.exists(_.paramSyms.contains(sym))
  
  private object Ctx:
    val default = Ctx(result = UnknownCons, fun = N, suppressEffect = false)
  
  
  /** [[ConstraintScope]] represents the current scope of constraints being
    * collected. There are four types of scopes (`forScc`, `forFun`): the global
    * scope `(N, N)`, the scope of an SCC in poly mode `(S, N)`, the scope of a
    * function in an SCC in poly mode `(S, S)`, and the scope of a function in
    * mono mode `(N, S)`. It contains the following information:
    *
    * @param forScc The symbol of the representative function of the SCC of the
    *   function being analyzed. 
    * @param forFun The symbol of the owning root function; (nested functions
    *   retain this).
    * @param constructor The active initializer, if any. It binds its own
    *   parameters and locals while sharing the enclosing scope's constraints.
    * @param constraints The constraints collected in this scope.
    * @param strategies The (solved) strategies from instantiation.
    *   [[constraints]] (endpoints) with [[strategies]] together contribute to
    *   [[StratScheme.strategies]].
    * @param valEnv The mapping from external value variables to local proxy
    *   variables, contributing to [[StratScheme.environment]].
    * @param effEnv The mapping from external effect variables to local proxy
    *   variables, contributing to [[StratScheme.environment]].
    * @param valVars The mapping from original value variables from the
    *   pre-analyzer to value variables local to this SCC. This ensures that
    *   each original variable is not shared between different SCCs.
    * @param effVars The mapping from original effect variables from the
    *   pre-analyzer to effect variables local to this SCC.
    */
  class ConstraintScope private (
    val forScc: Opt[TermSymbol],
    val forFun: Opt[TermSymbol],
    private[FlowConstraintsCollector] val constructor: Opt[ConstructorCall],
    val constraints: mutable.Buffer[Constraint[?]],
    val strategies: mutable.Buffer[Strat],
    val valEnv: LinkedHashMap[ValVar, ValVar],
    val effEnv: LinkedHashMap[EffVar, EffVar],
    val valVars: LinkedHashMap[ValVar, ValVar],
    val effVars: LinkedHashMap[EffVar, EffVar],
  ):
    val instId: Opt[InstantiationId] = constructor.map(_.path).orElse(if forScc.isEmpty then S(Nil) else N)

    private[FlowConstraintsCollector] def inConstructor(call: ConstructorCall): ConstraintScope =
      new ConstraintScope(forScc, forFun, S(call), constraints, strategies, valEnv, effEnv, valVars, effVars)
    
    def constrain[Var <: Strat](p: ProdStrat[Var], c: ConsStrat[Var]): Unit =
      constraints.append(Constraint(p, c))
    
    def constrainOpaque(v: ValVar): Unit =
      constrain(UnknownProd, v)
      constrain(v, UnknownCons)
    
    /** Whether `v` already has a representative in this scope. Global variables
     *  exist before collection, even when their bounds have not been solved yet.
     * ! This logic is related to the one in [[variable]] and should be kept in sync with it.
     */
    def hasVariable(v: StratVar[?]): Bool =
      forScc.isEmpty || (v match
        case v: ValVar => valVars.contains(v) || valEnv.contains(v)
        case v: EffVar => effVars.contains(v) || effEnv.contains(v)
      )
    
    /** Query the strategy variable for this scope. 
     * 
     *  - If in mono mode or the global scope in poly mode, use `v`.
     *  - If in other scopes in poly mode,
     *    - If `v` belongs to the current SCC, create a local copy of `v` for
     *      this scope and cache it in [[valVars]] / [[effVars]].
     *    - If `v` does not belong to the current SCC, create a local proxy of
     *      `v` for this scope and cache it in [[valEnv]] / [[effEnv]].
     */
    def variable[Var <: Strat](v: StratVar[Var]): Var = forScc match
      case S(forScc) =>
        val inScc = v.generatedForFun.flatMap(funToSccRep).contains(forScc)
        v match
          case v: ValVar =>
            if inScc then valVars.getOrElseUpdate(v, new ValVar(v.name, v.sourceSymbol, v.generatedForFun))
            else valEnv.getOrElseUpdate(v, ValVar.fresh(s"env_${v.name}", N, S(forScc)))
          case v: EffVar =>
            if inScc then effVars.getOrElseUpdate(v, new EffVar(v.name, v.sourceSymbol, v.generatedForFun))
            else effEnv.getOrElseUpdate(v, EffVar.fresh(s"env_${v.name}", N, S(forScc)))
      case N => v match
        case v: ValVar => v
        case v: EffVar => v
    
    def envBindings: Ls[VarBinding[?]] =
      (valEnv.iterator.map(VarBinding(_, _)) ++ effEnv.iterator.map(VarBinding(_, _))).toList
    
    def forActualRootFun(forFun: TermSymbol): ConstraintScope =
      assert(preAnalyzer.res.rootFunDefns.contains(forFun))
      new ConstraintScope(forScc, S(forFun), N, constraints, strategies, valEnv, effEnv, valVars, effVars)
  
  object ConstraintScope:
    def apply(forScc: Opt[TermSymbol], forFun: Opt[TermSymbol]): ConstraintScope =
      new ConstraintScope(
        forScc, forFun, N,
        constraints = mutable.Buffer.empty,
        strategies = mutable.Buffer.empty, 
        valEnv = LinkedHashMap.empty,
        effEnv = LinkedHashMap.empty,
        valVars = LinkedHashMap.empty,
        effVars = LinkedHashMap.empty,
      )
  
  val globalScope = ConstraintScope(N, N)
  
  val funToScc = MutMap.empty[TermSymbol, Ls[TermSymbol]]
  def funToSccRep(tSym: TermSymbol): Option[TermSymbol] = funToScc.get(tSym).map(_.head)
  
  // for fusing strictly internal parts of functions
  val synthesizedInstIdToFunSym = LinkedHashMap.empty[InstantiationId, TermSymbol]

  val allRealCtors = mutable.Buffer.empty[Ctor]
  private def registerCtor(c: Ctor)(using cc: ConstraintScope): Ctor =
    if cc.forScc.isEmpty then allRealCtors += c
    c
  
  private def lookupVariable(sym: Symbol)(using cc: ConstraintScope): Opt[ValVar] =
    cc.constructor.flatMap(_.lookup(sym)).orElse(preAnalyzer.res.generatedVars.get(sym).map(cc.variable))

  private def generatedVars(sym: Symbol)(using cc: ConstraintScope): ValVar = // TODO: tighten `Symbol` type!
    lookupVariable(sym).getOrElse(cc.variable(preAnalyzer.res.primitiveStratVar))
  
  private val unknownEffect = EffVar.fresh("unknown_effect", N, N)
  private def generatedEffects(sym: Symbol)(using cc: ConstraintScope): OptEffVar = // TODO: tighten `Symbol` type! // TODO: use at access sites of getters!
    preAnalyzer.res.generatedEffects.getOrElse(sym, unknownEffect).map(cc.variable)

  // A captured binding can change independently of any fields of its value.
  private val mutableCaptures = preAnalyzer.res.capturedVars.valuesIterator.flatten.collect:
    case sym: LocalVarSymbol if sym.mut => sym
  .toSet

  // An initializer from another compilation block may access outer bindings
  // that this block's pre-analysis has never seen.
  private def isSharedBinding(sym: LocalVarSymbol)(using cc: ConstraintScope): Bool =
    mutableCaptures(sym) || cc.constructor.exists(_.lookup(sym).isEmpty)
  
  /** [[Instantiator]] instantiates a strategy graph for a function producer
    * ([[FunProd]]), represented by a polymorphic splitting scheme
    * ([[StratScheme]]).
    * 
    * @param referSite The reference site that is instantiating the scheme.
    * @param referringTo The symbol of the function being instantiated.
   */
  private class Instantiator(
    referSite: ResultId,
    referringTo: TermSymbol,
  )(using cc: ConstraintScope):
    
    // The representative of the SCC of the function being instantiated.
    private val groupRep: TermSymbol = funToSccRep(referringTo).get
    
    // Instantiation copies the strategy graph preserving shared nodes. The
    // following maps ensure that each original strategy is copied once only.
    private val copiesOfValVar = LinkedHashMap.empty[ValVar, ValVar]
    private val copiesOfEffVar = LinkedHashMap.empty[EffVar, EffVar]
    private val copiesOfFunProd = MutMap.empty[FunProd, FunProd]
    private val copiesOfFunCons = MutMap.empty[FunCons, FunCons]
    private val copiesOfCtor = MutMap.empty[Ctor, Ctor]
    private val copiesOfCtorCons = MutMap.empty[CtorCons, CtorCons]
    
    private val existingVars = MutSet.empty[StratVar[?]]

    private def newInstantiation(instId: Opt[InstantiationId]): InstantiationId =
      cc.instId.getOrElse(Nil) ::: referSite :: instId.getOrElse(Nil)
    
    private def duplicateProdStrat[Var <: Strat](s: ProdStrat[Var]): ProdStrat[Var] = s match
      case v: ValVar => duplicateStratVar(v)
      case v: EffVar => duplicateStratVar(v)
      case p: FunProd => duplicateFunProd(p)
      case c: Ctor => duplicateCtor(c)
      case s: MarkerProdStrat => s
      case FieldSelEff(field) => FieldSelEff(duplicateStratVar(field))
      case FieldMutEff(field) => FieldMutEff(duplicateStratVar(field))
      case UnsafeEta => UnsafeEta

    private def duplicateConsStrat[Var <: Strat](c: ConsStrat[Var]): ConsStrat[Var] = c match
      case v: ValVar => duplicateStratVar(v)
      case v: EffVar => duplicateStratVar(v)
      case c: FunCons => duplicateFunCons(c)
      case c: CtorCons => duplicateCtorCons(c)
      case c: MarkerConsStrat => c
      case pAcc: PossibleAccumulator => duplicateStratVar(pAcc.s).asPossibleAccumulator
      case iPrm: IntoParam => duplicateStratVar(iPrm.s).asIntoParam
      case r: Reach => r.copy(reachable = duplicateStratVar(r.reachable))
      case m: EffectMask => m.map(duplicateStratVar)

    private def duplicateStratVar[Var <: Strat](s: StratVar[Var]): Var =
      assert(s.generatedForFun.flatMap(funToSccRep).contains(groupRep))
      def registerCopy(copy: Var): Var =
        cc.strategies += copy
        copy
      s match
        case s: ValVar => copiesOfValVar.getOrElseUpdate(s, registerCopy(ValVar.fresh(s.name, s.sourceSymbol, cc.forFun)))
        case s: EffVar => copiesOfEffVar.getOrElseUpdate(s, registerCopy(EffVar.fresh(s.name, s.sourceSymbol, cc.forFun)))
    
    private def duplicateFunProd(p: FunProd): FunProd = copiesOfFunProd.getOrElseUpdate(p, locally:
      val copy = new FunProd(p.exprId, S(newInstantiation(p.instantiationId)))(
        p.params.map(duplicateStratVar),
        p.requiredParamCount,
        p.restParam.map(duplicateStratVar),
        duplicateProdStrat(p.res),
        duplicateStratVar(p.capturedVarUpperbound),
        p.effect.map(duplicateStratVar)
      )
      cc.strategies += copy
      copy
    )

    private def duplicateFunCons(c: FunCons): FunCons = copiesOfFunCons.getOrElseUpdate(c, locally:
      val copy = new FunCons(c.exprId, S(newInstantiation(c.instantiationId)))(
        c.params.map(duplicateProdStrat),
        c.receiver.map(duplicateProdStrat),
        duplicateConsStrat(c.res), 
        c.effect.map(duplicateStratVar)
      )
      cc.strategies += copy
      copy
    )

    private def duplicateCtor(c: Ctor): Ctor = copiesOfCtor.getOrElseUpdate(c, locally:
      val fields = c.fields.map: f =>
        val slot = f.slot.map: s =>
          new MutableField(duplicateStratVar(s.assigned), duplicateStratVar(s.readEffect), duplicateStratVar(s.writeEffect))
        CtorField(f.name, duplicateProdStrat(f.initial), slot)
      val copy = registerCtor(new Ctor(c.exprId, S(newInstantiation(c.instantiationId)))(
        c.ctor,
        fields,
        c.argumentFields,
        c.effect.map(duplicateStratVar),
        c.mayAbort
      ))
      cc.strategies += copy
      copy
    )

    private def duplicateCtorCons(c: CtorCons): CtorCons = copiesOfCtorCons.getOrElseUpdate(c, locally:
      val instId = S(newInstantiation(c.instantiationId))
      val copy = c match
        case _: Dtor => new Dtor(c.exprId, instId)
        case s: FieldSel => new FieldSel(s.exprId, instId)(
          s.field, s.owner, duplicateStratVar(s.consVar), s.effect.map(duplicateStratVar))
        case w: FieldMut => new FieldMut(w.exprId, instId)(
          w.field, w.owner, duplicateProdStrat(w.value), w.effect.map(duplicateStratVar))
      cc.strategies += copy
      copy
    )

    private def copiedProdStrat[Var <: Strat](s: ProdStrat[Var]): ProdStrat[Var] = s match
      case v: ValVar => copiesOfValVar(v)
      case v: EffVar => copiesOfEffVar(v)
      case p: FunProd => copiesOfFunProd(p)
      case c: Ctor => copiesOfCtor(c)
      case s: MarkerProdStrat => s
      case FieldSelEff(field) => FieldSelEff(copiesOfValVar(field))
      case FieldMutEff(field) => FieldMutEff(copiesOfValVar(field))
      case UnsafeEta => UnsafeEta

    private def copiedConsStrat[Var <: Strat](c: ConsStrat[Var]): ConsStrat[Var] = c match
      case v: ValVar => copiesOfValVar(v)
      case v: EffVar => copiesOfEffVar(v)
      case c: FunCons => copiesOfFunCons(c)
      case d: CtorCons => copiesOfCtorCons(d)
      case c: MarkerConsStrat => c
      case pAcc: PossibleAccumulator => copiesOfValVar(pAcc.s).asPossibleAccumulator
      case iPrm: IntoParam => copiesOfValVar(iPrm.s).asIntoParam
      case r: Reach => r.copy(reachable = copiesOfEffVar(r.reachable))
      case m: EffectMask => m.map(copiesOfEffVar)

    def instantiate(scheme: StratScheme): ValVar =
      // Establish mapping from the scheme's proxy strategy variables to the
      // environment strategy variables. See `StratScheme.environment`.
      for b <- scheme.environment do
        def bind[Var <: Strat](b: VarBinding[Var]): Unit =
          if cc.hasVariable(b.external) then existingVars += b.proxy
          b.proxy match
            case proxy: ValVar => copiesOfValVar(proxy) = cc.variable(b.external)
            case proxy: EffVar => copiesOfEffVar(proxy) = cc.variable(b.external)
        bind(b)
      
      // Traverses the strategy to duplicate the SCC. It copies structural fields and
      // leave solved edges empty until every strategy has a copy, because e.g.,
      // a strategy can be an upper bound of its own result.
      val s = duplicateStratVar(scheme.s)
      scheme.strategies.foreach:
        case p: ProdStrat[?] => duplicateProdStrat(p)
        case c: ConsStrat[?] => duplicateConsStrat(c)
      
      // Internal variables inherit solved bounds without repeating their internal
      // interactions. Existing environment variables can have bounds from other
      // instances, including pending constraints, so tey must be solved again.
      def copyBounds[Var <: Strat](original: StratVar[Var], copy: StratVar[Var]): Unit =
        if existingVars(original) then
          original.lowerBounds.foreach(p => cc.constrain(copiedProdStrat(p), copy))
          original.upperBounds.foreach(c => cc.constrain(copy, copiedConsStrat(c)))
        else
          original.lowerBounds.foreach(p => copy.lowerBounds += copiedProdStrat(p))
          original.upperBounds.foreach(c => copy.upperBounds += copiedConsStrat(c))
      copiesOfValVar.foreach(copyBounds)
      copiesOfEffVar.foreach(copyBounds)
      
      for (original, copy) <- copiesOfFunProd; dst <- original.dsts do
        copy.dsts += dst.match
          case c: FunCons => copiesOfFunCons(c)
          case c: MarkerConsStrat => c
      for (original, copy) <- copiesOfFunCons; src <- original.srcs do
        copy.srcs += src.match
          case p: FunProd => copiesOfFunProd(p)
          case p: MarkerProdStrat => p
      for (original, copy) <- copiesOfCtor; dst <- original.dsts do
        copy.dsts += dst.match
          case d: CtorCons => copiesOfCtorCons(d)
          case c: MarkerConsStrat => c
      for (original, copy) <- copiesOfCtorCons; src <- original.srcs do
        copy.srcs += src.match
          case c: Ctor => copiesOfCtor(c)
          case p: MarkerProdStrat => p
      
      s
  
  end Instantiator
  
  private def instantiate(
    scheme: StratScheme,
    referSite: ResultId,
    referringTo: TermSymbol,
  )(using cc: ConstraintScope): ValVar =
    new Instantiator(referSite, referringTo).instantiate(scheme)
  
  /** Maps a function (symbol) to its corresponding polymorphic splitting scheme. */
  private val funToScheme = MutMap.empty[TermSymbol, StratScheme]

  /** Analyze and prepare reusable function schemes ([[StratScheme]]) and store
   *  them into [[funToScheme]].
   */
  // TODO: analyze in mono mode too!
  private def analyze(): Unit =
    if !mono then
      // Computing the StratScheme for each scc group, this way the sccs of the call graph is
      // never materialized
      object SccStratSchemeAnalysis extends SccAnalysis[TermSymbol]:
        protected def successors(f: TermSymbol): Ls[TermSymbol] =
          var callees = Ls.empty[TermSymbol]
          object CollectAllReferredFun extends BlockTraverser:
            // A constructor can call back into the function allocating it. Include
            // these references before solving the function's recursive group.
            private val visited = MutSet.empty[ClassSymbol]
            private def visit(cls: ClassSymbol): Unit =
              if visited.add(cls) then cls.irClsLikeDefn.foreach: definition =>
                parentClass(definition).foreach(visit)
                applyBlock(definition.preCtor)
                applyBlock(definition.ctor)
            override def applyResult(r: Result): Unit =
              r match
              case CtorProducer(cls: ClassSymbol, _, _) => visit(cls)
              case _ => ()
              super.applyResult(r)
            override def applyPath(p: Path): Unit = p match
              case FunRef(callee, _) if preAnalyzer.res.rootFunDefns.contains(callee) =>
                callees ::= callee
              case _ => super.applyPath(p)
          CollectAllReferredFun.applyBlock(preAnalyzer.res.rootFunDefns(f).body)
          callees
        protected def isHandled(f: TermSymbol) = funToScheme.contains(f)
        protected def handleScc(groupedFuns: Ls[TermSymbol], sccId: Int): Unit =
          for f <- groupedFuns do funToScc(f) = groupedFuns
          val groupRep = groupedFuns.head
          ConstraintScope(Some(groupRep), N).givenIn: cc ?=>
            given Ctx = Ctx.default
            for funSym <- groupedFuns do
              given ConstraintScope = cc.forActualRootFun(funSym)
              processFunctionDefn(preAnalyzer.res.funSymToFunDefn(funSym))
            if nonAffineTracking then
              for
                sym <- preAnalyzer.res.nonAffineSyms
                stratVar <- preAnalyzer.res.generatedVars.get(sym)
                if stratVar.generatedForFun.flatMap(funToSccRep).contains(groupRep)
              do cc.constrain(cc.variable(stratVar), NonAffine)
            
            val solver = new FlowConstraintSolver(FlowConstraintsCollector.this)(cc)
            solver.solve()
            
            val strategies =
              (
                cc.constraints.iterator.flatMap(c => Iterator(c.prod, c.cons)) ++
                cc.strategies.iterator
              ).distinct.toList
            val environment = cc.envBindings
            for funSym <- groupedFuns do
              funToScheme(funSym) = StratScheme(generatedVars(funSym), strategies, environment)
      
      end SccStratSchemeAnalysis
      
      SccStratSchemeAnalysis.queryAll(preAnalyzer.res.rootFunDefns.keys)
    end if
  end analyze
  
  /** Collect the program's constraints by processing the program recursively,
   * and then assemble the program's global constraints.
   */
  private def collect(): Unit =
    // collect constraints from the top-level block
    globalScope.givenIn: cc ?=>
      cc.constrain(preAnalyzer.res.primitiveStratVar, UnknownCons)
      cc.constrain(UnknownProd, preAnalyzer.res.primitiveStratVar)
      cc.constrain(UnsafeEta, unknownEffect)
      processBlock(preAnalyzer.pgrm.main)(using cc, Ctx.default)

      // this places non-affine constraints correctly:
      // - in mono mode there are no per-scc collectors,
      // so the global collector gets all the relevant non-affine constraints;
      // - in poly mode, non-affine constraints on scc-owned symbols are handled
      // in their scc strat scheme, and the global collector collects the remaining constriants
      if nonAffineTracking then
        for
          sym <- preAnalyzer.res.nonAffineSyms
          stratVar <- preAnalyzer.res.generatedVars.get(sym)
          if mono || stratVar.generatedForFun.isEmpty
        do cc.constrain(stratVar, NonAffine)

      // The worksheet displays even private values and later blocks can
      // call private functions using their original calling convention.
      def exposed(d: Defn): Bool = (d.visibility is Visibility.Public) || exposedSymbols(d.sym)

      for
        (tsym, defn) <- preAnalyzer.res.rootValDefns
        if exposed(defn)
      do
        cc.constrain(generatedVars(tsym), UnknownCons)

      if mono then
        for
          (_, fun) <- preAnalyzer.res.rootFunDefns
          if exposed(fun)
        do
          cc.constrain(generatedVars(fun.dSym), UnknownCons)
      else
        for (funSym, fun) <- preAnalyzer.res.rootFunDefns do
          val scheme = funToScheme(funSym)
          val synthesizedRefUid =
            preAnalyzer.res.funSymToFunDefn(funSym).sym.asMemberRef(funSym).uid
          val selfProd = instantiate(scheme, synthesizedRefUid, funSym)
          cc.constrain(selfProd, UnknownCons)
          val selfInstId = synthesizedRefUid :: Nil
          synthesizedInstIdToFunSym(selfInstId) = funSym
    
  end collect
    
  private def processFunctionBody(
    resName: String,
    params: NELs[LoweredParamList],
    body: Block,
    funLamId: FunId,
    annotations: Ls[Annot],
  )(using cc: ConstraintScope, ctx: Ctx): ValProd =
    def paramListFunId(whichParamList: Int): FunId =
      funLamId match
        case (sym: TermSymbol, -1) => (sym, whichParamList)
        case lambdaExprId: ResultId =>
          assert(whichParamList == 0)
          lambdaExprId
        case other => lastWords(s"unexpected funLamId shape: $other")
    val res = ValVar.fresh(resName, N, cc.forFun)
    val sourceSymbol = funLamId match
      case (sym: TermSymbol, _) => S(sym)
      case _: ResultId => N
    val suppressEffect = annotations.exists(_.isInstanceOf[Annot.Pure])
    params.foreach: ps =>
      cc.constructor.foreach(call => ps.allParams.foreach(p => call.bind(p.sym)))
      ps.restParam.foreach: p =>
        cc.constrainOpaque(generatedVars(p.sym))
      // * The argument of an optional parameter may be omitted, in which case the parameter is
      // * `null`, a value that is not tracked by the analysis.
      ps.params.drop(ps.paramCountLB).foreach: p =>
        cc.constrain(UnknownProd, generatedVars(p.sym))
    val (bodyEffect, latentEffect): (OptEffVar, OptEffVar) =
      if suppressEffect then (NoEffVar, NoEffVar)
      else
        val raw = EffVar.fresh(s"body_$funLamId", sourceSymbol, cc.forFun)
        val reachable = EffVar.fresh(s"reach_$funLamId", sourceSymbol, cc.forFun)
        val latent = EffVar.fresh(s"effect_$funLamId", sourceSymbol, cc.forFun)
        val mask = EffectMask(raw, reachable, latent)
        cc.constrain(raw, mask)
        cc.constrain(reachable, mask)
        val input = Reach(reachable, positive = true)
        // All parameter lists supply inputs to the final body. The captures
        // of the first list exclude these parameters and include outer values.
        for ps <- params; p <- ps.allParams do cc.constrain(generatedVars(p.sym), input)
        preAnalyzer.res.foreachCapture(paramListFunId(0)): sym =>
          lookupVariable(sym).foreach(cc.constrain(_, input))
        (raw, latent)
    val funValueStrat = params.zipWithIndex.foldRight[ValProd](res):
      case ((ps, whichParamList), acc) =>
        val plFunId = paramListFunId(whichParamList)
        // A declared curried function runs its body only at the final list.
        // Applying earlier parameter lists only captures arguments and is pure.
        val effectParamList: OptEffVar =
          if whichParamList == params.size - 1 then latentEffect
          else NoEffVar
        val capUB = ValVar.fresh(s"cap_ub_$plFunId", N, cc.forFun)
        for
          v <- preAnalyzer.res.capturedVars.getOrElse(plFunId, Nil)
          captured <- lookupVariable(v)
        do
          cc.constrain(captured, capUB)
        new FunProd(plFunId, cc.instId)(
          ps.params.map(p => generatedVars(p.sym)),
          ps.paramCountLB,
          ps.restParam.map(p => generatedVars(p.sym)),
          acc,
          capUB,
          effectParamList)
    
    given ctx: Ctx = Ctx(
      result = res,
      fun = S(FunCtx(bodyEffect, params)),
      suppressEffect = suppressEffect
    )
    processBlock(body)
    funValueStrat

  private def processFunctionDefn(fun: FunDefn)(using cc: ConstraintScope, ctx: Ctx): Unit =
    val isRoot = preAnalyzer.res.rootFunDefns.contains(fun.dSym)
    val belongsToCurrentScope = !isRoot || cc.forFun.contains(fun.dSym)
    if mono || belongsToCurrentScope then
      given ConstraintScope = if belongsToCurrentScope 
        then cc // If belongs to the current scope: just reuse the scope
        else cc.forActualRootFun(fun.dSym) // If mono mode: create scope
      fun.params match
      case Nil =>
        given ctx: Ctx = Ctx(
          result = generatedVars(fun.dSym),
          fun = S(FunCtx(generatedEffects(fun.dSym), Nil)), 
          suppressEffect = fun.annotations.exists(_.isInstanceOf[Annot.Pure])
        )
        processBlock(fun.body)(using cc, ctx)
      case nel: NELs[?] =>
        val funProdStrat = processFunctionBody(
          s"${fun.dSym.nme}_res",
          nel,
          fun.body,
          (fun.dSym, -1),
          fun.annotations)
        cc.constrain(funProdStrat, generatedVars(fun.dSym))
    
  /** An allocation and all its super calls initialize one receiver. Keeping the receiver
    * behind a variable lets a field contain `this`, even before we have collected all
    * the initializers and built the [[Ctor]].
    */
  private class Receiver(using cc: ConstraintScope):
    val self = ValVar.fresh("this", N, cc.forFun)
    // Publishing or writing through this can change ordinary properties before freezing.
    var mayWriteBeforeFreeze = false
    val fields = LinkedHashMap.empty[TermSymbol, ValProd]
    val effect = EffVar.fresh("init", N, cc.forFun)
    // A loop or a call can diverge even when it has no observable effects.
    var mayAbort = false

  /** Bind the lowered constructor's parameters and locals afresh at each allocation.
    * The enclosing scope still owns the constraints, captured variables and SCC.
    * Super calls have their own parameters and share the receiver's field slots.
    */
  private class ConstructorCall(
    val definition: ClsLikeDefn,
    site: ResultId,
    val receiver: Receiver,
    arguments: Ls[ValProd],
  )(using cc: ConstraintScope):
    private val outer = cc.constructor
    val path = cc.instId.getOrElse(Nil) :+ site
    private val locals = MutMap.empty[Symbol, ValVar]
    private val forwarded = MutMap.empty[ValVar, TermSymbol]

    def bind(sym: Symbol): ValVar =
      locals.getOrElseUpdate(sym, ValVar.fresh(sym.nme, S(sym), cc.forFun))

    def lookup(sym: Symbol): Opt[ValVar] = locals.get(sym).orElse:
      // Scoped lists the block member of a local function, including forward
      // references. Give each definition in that binding its own variable
      // so closures from different allocations do not share arguments.
      if sym.asBlkMember.exists(locals.contains) then S(bind(sym))
      else outer.flatMap(_.lookup(sym))
    def exposeThis(sym: ThisSymbol): ValProd =
      if definition.isym is sym then
        receiver.mayWriteBeforeFreeze = true
        receiver.self
      else outer.fold[ValProd](UnknownProd)(_.exposeThis(sym))
    def contains(cls: ClassSymbol): Bool = (definition.isym is cls) || outer.exists(_.contains(cls))

    locals(definition.isym) = receiver.self
    private val params = (definition.paramsOpt.iterator ++ definition.auxParams)
      .flatMap(_.allParams).map(p => bind(p.sym)).toList
    // External calls supply no arguments here. Local calls have matching arity
    // by construction (see initialize).
    private val actuals = Map.from(params.lazyZip(arguments))
    params.foreach(p => cc.constrain(actuals.getOrElse(p, UnknownProd), p))
    private def addField(sym: TermSymbol): Unit =
      receiver.fields(sym) = bind(sym)
    definition.privateFields.foreach(addField)
    definition.publicFields.foreach((_, sym) => addField(sym))

    // Lifting initializes an immutable private capture with an AssignField.
    // A mutable field can also be assigned later by a closure on this receiver.
    def privateSlot(self: ThisSymbol, symbol: Opt[MemberSymbol]): Opt[ValVar] =
      if definition.isym isnt self then N
      else for
        field <- symbol.flatMap(_.asTrm)
        if (field.k is syntax.ImmutVal) && definition.privateFields.contains(field)
      yield
        val slot = locals(field)
        receiver.fields(field) = slot
        forwarded.filterInPlace((_, stored) => stored isnt field)
        slot

    def define(field: TermSymbol, rhs: ValProd): Unit =
      if !receiver.fields.contains(field) then bind(field)
      else rhs match
        case param: ValVar if actuals.contains(param) =>
          // Keep the original endpoint. In `loop(Cons(x, acc))`, the accumulator
          // marker must reach the same variable that receives the recursive call.
          receiver.fields(field) = actuals(param)
          forwarded(param) = field
        case _ => ()

    // A field can hold a computed value or a parent argument. Only project fields
    // whose defining store took its value directly from an argument variable.
    def argumentFields: Ls[SelField] = params.flatMap(forwarded.get)
  end ConstructorCall

  private def initialize(
    cls: ClassSymbol, site: ResultId, argss: Ls[Ls[Arg]], values: Ls[ValProd], receiver: Receiver,
  )(using cc: ConstraintScope): Opt[ConstructorCall] =
    for
      definition <- cls.irClsLikeDefn
      if definition.bufferable.isEmpty && !cc.constructor.exists(_.contains(cls))
      // A parent store dispatches to an overriding setter before the child's
      // private backing field exists. Computed keys can also hide a property.
      // Keep the super call opaque whenever a property can have two meanings.
      if definition.methodKeys.isEmpty && !definition.publicFields.exists: (_, field) =>
        receiver.fields.keysIterator.exists(other => !other.isPrivate && other.nme == field.nme)
      lists = definition.paramsOpt.fold(definition.auxParams)(_ :: definition.auxParams)
      // A partial application has not run the initializer. Lifting and flattening
      // can change the calling convention, so compare against the current IR.
      if (lists.isEmpty && values.isEmpty) || lists.corresponds(argss):
        (ps, args) => ps.restParam.isEmpty && ps.params.size == args.size
    yield
      val call = new ConstructorCall(definition, site, receiver, values)
      val scope = cc.inConstructor(call)
      val ctx = Ctx(UnknownCons, S(FunCtx(receiver.effect, lists)), suppressEffect = false)
      processBlock(definition.preCtor)(using scope, ctx)
      processBlock(definition.ctor)(using scope, ctx)
      call
  end initialize

  private def freshSlot(name: Str, symbol: Opt[TermSymbol])(using cc: ConstraintScope): MutableField =
    new MutableField(
      ValVar.fresh(s"assigned_$name", symbol, cc.forFun),
      EffVar.fresh("read", symbol, cc.forFun),
      EffVar.fresh("write", symbol, cc.forFun))

  /** Pair each initial value with a slot if the property can change. With
    * no slot, reads always see the initial value. A slot can also describe
    * a property that may freeze after initialization. Its write effect then
    * includes the possible exception, even when no code reads the field.
    *
    * A constructor wrapper freezes according to the configuration of its
    * defining block. A wrapper from another block may return either kind.
    */
  private def instanceFields(
    site: Result, cls: ClassSymbol, receiver: Receiver,
  )(using cc: ConstraintScope): Ls[CtorField] =
    val writable = site match
      case i: Instantiate => S(noFreeze || i.mut)
      case _: Call if preAnalyzer.res.definedClasses(cls) => S(noFreeze)
      case _: Call => N
      case _ => die
    receiver.fields.iterator.map: (sym, initial) =>
      // JS setters still update their private backing slots on a frozen object.
      val setter = (sym.k is syntax.MutVal) && !sym.annotations.exists(_.exists(_.isInstanceOf[Annot.PlainField]))
      val canWrite = sym.isPrivate || setter || writable.contains(true)
      val slot =
        if !canWrite && writable.isDefined && !receiver.mayWriteBeforeFreeze then N
        else
          val slot = freshSlot(sym.nme, S(sym))
          // A data property may change during initialization, yet a later
          // assignment can throw. Never drop or move such an assignment.
          if !canWrite then cc.constrain(UnsafeEta, slot.writeEffect)
          S(slot)
      CtorField(sym, initial, slot)
    .toList
  end instanceFields

  private def processClsLikeDefn(cls: ClsLikeDefn)(using cc: ConstraintScope, ctx: Ctx): Unit =
    // Defining a subclass evaluates its parent path. The class symbol used
    // by the super call cannot keep the receiver of o.Base alive on its own.
    cls.parentPath.foreach(constrainOpaqueResult)
    cls.methodKeys.valuesIterator.foreach(constrainOpaqueResult)
    cls.privateFields.foreach: sym => 
      cc.constrainOpaque(generatedVars(sym))
    cls.publicFields.foreach: (_, tsym) => 
      cc.constrainOpaque(generatedVars(tsym))
    cls.methods.foreach: fun =>
      cc.constrainOpaque(generatedVars(fun.dSym))
      fun.params.foreach(_.allParams.foreach(p => cc.constrainOpaque(generatedVars(p.sym))))
      processBlock(fun.body)(using cc, Ctx(UnknownCons, S(FunCtx(cc.variable(unknownEffect), fun.params)), fun.annotations.exists(_.isInstanceOf[Annot.Pure])) /* methods are always considered impure; we don't track their effects */)
    // The single emitted body can also run from outside this program. Keep its
    // uses of captured values live without mixing unknown arguments into local calls.
    val receiver = new Receiver
    val external = new ConstructorCall(cls, cls.sym.asMemberRef(cls.isym).uid, receiver, Nil)
    cc.constrainOpaque(receiver.self)
    val shared = cc.inConstructor(external)
    val externalCtx = Ctx(UnknownCons, S(FunCtx(receiver.effect, Nil)), suppressEffect = false)
    processBlock(cls.preCtor)(using shared, externalCtx)
    processBlock(cls.ctor)(using shared, externalCtx)
    receiver.fields.valuesIterator.foreach(cc.constrain(_, UnknownCons))
    cls.companion.foreach: mod =>
      mod.methodKeys.valuesIterator.foreach(constrainOpaqueResult)
      mod.privateFields.foreach: sym => 
        cc.constrainOpaque(generatedVars(sym))
      mod.publicFields.foreach: (_, tsym) =>
        cc.constrainOpaque(generatedVars(tsym))
      mod.methods.foreach: fun =>
        processFunctionDefn(fun)
      processBlock(mod.ctor)(using cc, Ctx(UnknownCons, S(FunCtx(cc.variable(unknownEffect), Nil)), suppressEffect = false) /* FIXME: ctor effects should NOT be discarded */)
  
  private def constrainOpaqueResult(r: Result)(using cc: ConstraintScope, ctx: Ctx): Unit =
    cc.constrain(processResult(r), UnknownCons)

  private def constrainEffect(prod: EffProd)(using cc: ConstraintScope, ctx: Ctx): Unit =
    ctx.currentEffect.foreach(effect => cc.constrain(prod, effect))

  private def processBlock(b: Block)(using cc: ConstraintScope, ctx: Ctx): Unit =
    val instId = cc.instId
    b match
    case Return(res) => cc.constrain(processResult(res), ctx.result)
    case Throw(exc, annotations) =>
      cc.constructor.foreach(_.receiver.mayAbort = true)
      if annotations.exists(_.isInstanceOf[Annot.Pure]) then
        // TODO: the @pure annotation on throw also suppresses the effects of
        // the result, including any arguments used to construct the error.
        constrainOpaqueResult(exc)(using cc, ctx.copy(suppressEffect = true))
      else
        constrainEffect(UnsafeEta)
        constrainOpaqueResult(exc)
    case Match(scrut, arms, dflt, rest) =>
      val scrutStrat = processResult(scrut)
      cc.constrain(scrutStrat, new Dtor(scrut.uid, instId))
      for case (Case.Cls(cls, path), _) <- arms do
        cc.constrain(processResult(path), UnknownCons)
      (arms.map(_._2) ++ dflt).foreach(processBlock)
      processBlock(rest)
    case Label(l, loop, body, rest) =>
      if loop then cc.constructor.foreach(_.receiver.mayAbort = true)
      processBlock(body)
      processBlock(rest)
    case Break(label) => ()
    case Continue(label) => ()
    case Scoped(syms, body) =>
      cc.constructor.foreach(call => syms.foreach(call.bind))
      processBlock(body)
    case Begin(sub, rest) =>
      processBlock(sub)
      processBlock(rest)
    case Assign(NoSymbol, call @ Call(Value.SimpleRef(parent), argss), rest)
        if (parent is Elaborator.State.superSymbol) && cc.constructor.isDefined =>
      val current = cc.constructor.get
      val values = argss.iterator.flatten.map(arg => processResult(arg.value)).toList
      val base = parentClass(current.definition)
      if argss.exists(_.exists(_.spread.isDefined)) ||
          !base.exists(cls => initialize(cls, call.uid, argss, values, current.receiver).isDefined)
      then
        values.foreach(cc.constrain(_, UnknownCons))
        current.receiver.mayWriteBeforeFreeze = true
        cc.constrainOpaque(current.receiver.self)
        constrainEffect(UnsafeEta)
      processBlock(rest)
    case Assign(lhs, rhs, rest) =>
      val rhsStrat = processResult(rhs)
      lhs.match
        case NoSymbol => ()
        case lhs: LocalVarSymbol =>
          if isSharedBinding(lhs) then
            constrainEffect(UnsafeEta)
          cc.constrain(rhsStrat, generatedVars(lhs))
      processBlock(rest)
    case TryBlock(sub, finallyDo, rest) =>
      processBlock(sub)
      processBlock(finallyDo)
      processBlock(rest)
    case store @ AssignField(lhs, _, rhs, rest) =>
      val local = lhs match
        case Value.This(self) => cc.constructor.flatMap(_.privateSlot(self, store.symbol))
        case _ => N
      local match
        case S(field) => cc.constrain(processResult(rhs), field)
        case N => TrackableField(store.symbol) match
          case S((field, owner)) =>
            val from = processResult(lhs)
            val value = processResult(rhs)
            cc.constrain(from, new FieldMut(store.targetId, instId)(field, owner, value, ctx.currentEffect))
          case N =>
            constrainEffect(UnsafeEta)
            constrainOpaqueResult(lhs)
            constrainOpaqueResult(rhs)
      processBlock(rest)
    case AssignDynField(lhs, fld, kind, rhs, rest) =>
      constrainEffect(UnsafeEta)
      constrainOpaqueResult(lhs)
      constrainOpaqueResult(fld)
      constrainOpaqueResult(rhs)
      processBlock(rest)
    case Define(defn, rest) =>
      defn match
      case ValDefn(tsym, sym, rhs) =>
        val rhsStrat = processResult(rhs)
        cc.constructor.foreach(_.define(tsym, rhsStrat))
        cc.constrain(rhsStrat, generatedVars(tsym))
      case fun: FunDefn =>
        // The eta optimizer requires lifting.
        // Other definitions are deliberately opaque.
        constrainEffect(UnsafeEta)
        processFunctionDefn(fun)
      case cls: ClsLikeDefn =>
        constrainEffect(UnsafeEta)
        processClsLikeDefn(cls)
      processBlock(rest)
    case End(msg) => ()
    case Unreachable(_) => ()
    
  private def processResult(r: Result)(using cc: ConstraintScope, ctx: Ctx): ValProd =
    val instId = cc.instId
    def freshCallEffect(): EffVar =
      val effect = EffVar.fresh("call_effect", N, cc.forFun)
      // A function's body receives the call's effects before masking.
      constrainEffect(effect)
      effect

    def select(sel: Result, from: ValProd, field: SelField, owner: CtorCls): ValVar =
      val res = ValVar.fresh("sel_res", N, cc.forFun)
      cc.constrain(from, new FieldSel(sel.uid, instId)(field, owner, res, ctx.currentEffect))
      res

    // * A cast passes its operand through; a checked one may also throw.
    def cast(value: ValProd, check: Bool): ValProd =
      if check then constrainEffect(UnsafeEta)
      cc.constrain(value, UnknownCons)
      value

    def callee(fun: Path): (target: ValProd, receiver: Opt[ValProd]) = fun match
      case sel@TrackableField(from, field -> owner) =>
        val receiver = processResult(from)
        (select(sel, receiver, field, owner), S(receiver))
      case c: CastPath =>
        // JS erases the cast, preserving the receiver of a field call.
        val (target, receiver) = callee(c.value)
        (cast(target, c.check), receiver)
      case _ => (processResult(fun), N)

    def handleCallLike(callId: CallId, fStrat: ValProd, receiver: Opt[ValProd], args: List[Arg]): ValProd =
      val argsStrat = args.map(a => processResult(a.value))
      if args.exists(_.spread.isDefined) then
        // TODO: preserve callee-effect precision for spread calls
        // * Needs to address [todo:effectful-spreads]
        constrainEffect(UnsafeEta)
        cc.constrain(fStrat, UnknownCons)
        receiver.foreach(cc.constrain(_, UnknownCons))
        argsStrat.foreach(arg => cc.constrain(arg, UnknownCons))
        UnknownProd
      else
        val callRes = ValVar.fresh("call_res", N, cc.forFun)
        val effect: OptEffVar = callId.exprId.getResult match
          case call: Call if FlowAnalysis.hasPureAnnotation(call, callId.whichArgList) => NoEffVar
          case _ => freshCallEffect()
        cc.constrain(fStrat, new FunCons(callId, instId)(
          argsStrat,
          receiver,
          callRes,
          effect,
        ))
        callRes
    r match
      case sel@TrackableSelect(from, field, owner) =>
        val fromStrat = from match
          // Reading this.x does not expose the receiver to other code.
          case Value.This(sym) => cc.constructor.flatMap(_.lookup(sym)).getOrElse(UnknownProd)
          case _ => processResult(from)
        select(sel, fromStrat, field, owner)
      case c@CtorProducer(ctor, argss, selectedFrom) =>
        selectedFrom.foreach(constrainOpaqueResult)
        val values = argss.iterator.flatten.map(arg => processResult(arg.value)).toList
        def opaque(): ValProd =
          constrainEffect(UnsafeEta)
          values.foreach(cc.constrain(_, UnknownCons))
          UnknownProd
        if argss.exists(_.exists(_.spread.isDefined)) then opaque()
        else ctor match
          case cls: ClassSymbol =>
            val receiver = new Receiver
            initialize(cls, c.uid, argss, values, receiver) match
              case N => opaque()
              case S(call) =>
                constrainEffect(receiver.effect)
                if receiver.mayAbort then cc.constructor.foreach(_.receiver.mayAbort = true)
                val prod = registerCtor(new Ctor(c.uid, instId)(
                  cls, instanceFields(c, cls, receiver), call.argumentFields, receiver.effect, receiver.mayAbort))
                cc.constrain(prod, receiver.self)
                prod
          case _: ModuleOrObjectSymbol =>
            registerCtor(new Ctor(c.uid, instId)(ctor, Nil, Nil, NoEffVar, mayAbort = false))
          case size: Int =>
            val writable = c match
              case tup: Tuple => noFreeze || tup.mut
              case _ => die
            val fields = values.iterator.zipWithIndex.map: (value, i) =>
              CtorField(i, value, if writable then S(freshSlot(i.toString, N)) else N)
            .toList
            registerCtor(new Ctor(c.uid, instId)(size, fields, fields.map(_.name), NoEffVar, mayAbort = false))
      case c@Call(fun, argss) =>
        cc.constructor.foreach(_.receiver.mayAbort = true)
        val (target, receiver) = callee(fun)
        // Each later list calls the preceding result without a receiver.
        argss.iterator.zipWithIndex.foldLeft(target):
          case (fStrat, (args, whichArgList)) =>
            handleCallLike((c.uid, whichArgList), fStrat, if whichArgList == 0 then receiver else N, args)
      case i@Instantiate(_, cls, argss) =>
        constrainEffect(UnsafeEta)
        constrainOpaqueResult(cls)
        argss.flatten.foreach(a => constrainOpaqueResult(a.value))
        UnknownProd
      case lam@Lambda(ps, body) =>
        processFunctionBody("lam_res", ps ne_:: Nil, body, lam.uid, Nil)
      case _: Tuple => lastWords("should be handled in CtorProducer")
      case Record(_, fields) =>
        if fields.exists(_.spread) then constrainEffect(UnsafeEta)
        fields.foreach:
          case RcdArg(idx, value) =>
            idx.foreach(p => cc.constrain(processResult(p), UnknownCons))
            cc.constrain(processResult(value), UnknownCons)
        UnknownProd
      case refSite @ FunRef(f, selectedFrom) =>
        // ? [todo:harry-0]
        // ? It's a special case for module getters but I'm not sure if
        // ? this is good enough. It just conservatively marks it unsafe.
        if f.irFunDefn.fold(!f.isAccessPure)(_.params.isEmpty) then constrainEffect(UnsafeEta)
        refSite match
          case DynSelect(_, key, DynSelectKind.Member(_)) => cc.constrain(processResult(key), UnknownCons)
          case SuperSelect(_, base, key) =>
            cc.constrain(processResult(base), UnknownCons)
            cc.constrain(processResult(key), UnknownCons)
          case _ => ()
        for qual <- selectedFrom do
          cc.constrain(processResult(qual), UnknownCons)
        funToScheme.get(f) match
        case Some(fScheme) =>
          instantiate(fScheme, refSite.uid, f)
        case None => generatedVars(f)
      case s @ SuperSelect(qual, base, key) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(key), UnknownCons)
        cc.constrain(processResult(qual), UnknownCons)
        cc.constrain(processResult(base), UnknownCons)
        generatedVars(s.symbol)
      case s @ Select(qual, name) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(qual), UnknownCons)
        s.symbol.fold(UnknownProd): selSym =>
          generatedVars(selSym)
      case DynSelect(qual, fld, kind) =>
        constrainEffect(UnsafeEta)
        cc.constrain(processResult(qual), UnknownCons)
        cc.constrain(processResult(fld), UnknownCons)
        kind match
          case DynSelectKind.Member(sym) => generatedVars(sym)
          case DynSelectKind.ArrayIdx | DynSelectKind.Unknown => UnknownProd
      case Cast(value, _, check) => cast(processResult(value), check)
      case Value.MemberRef(_, disamb) =>
        disamb match
        case _: ClassSymbol | _: PatternSymbol =>
          // Just accessing the binding is pure.
          ()
        case sym: TermSymbol =>
          // (Accessing mutable fields is a Select)
          if !sym.isAccessPure then constrainEffect(UnsafeEta)
        case _: ModuleOrObjectSymbol =>
          lastWords("module/object references should be handled by CtorProducer")
        case _: TypeAliasSymbol =>
          lastWords("type aliases should not occur as runtime member references")
        generatedVars(disamb)
      case Value.SimpleRef(sym: LocalVarSymbol) if sym.mut && isSharedBinding(sym) =>
        if !ctx.fun.exists(_.isOwnParam(sym)) then constrainEffect(UnsafeEta)
        generatedVars(sym)
      case Value.SimpleRef(sym) => generatedVars(sym)
      case Value.This(sym) => cc.constructor.fold[ValProd](UnknownProd)(_.exposeThis(sym))
      case Value.Lit(lit) => UnknownProd

  analyze()
  collect()
  
end FlowConstraintsCollector


/** The solver has to solve constraints from different scopes (either SCCs or
 *  the global scope) separately. [[collector]] specifies the states and options
 *  for the whole program, and [[scope]] specifies the actual set of constraints
 *  to be solved.
 */
class FlowConstraintSolver(
  val collector: FlowConstraintsCollector,
)(
  val scope: collector.ConstraintScope
):
  given tl: TraceLogger = collector.tl
  given fState: FlowAnalysis.State = collector.fState
  given eState: Elaborator.State = collector.eState
  given preAnalyzer: FlowPreAnalyzer = collector.preAnalyzer
  given Raise = preAnalyzer.raise
  given SymbolPrinter = preAnalyzer.traceSymbolPrinter
  
  // * These buffers are for deforatation
  // ! TODO: don't populate them when the analysis is not used for deforestation
  val ctorProdsWithDsts = mutable.Buffer.empty[Ctor]
  val ctorConssWithSrcs = mutable.Buffer.empty[CtorCons]
  val funProdsWithDsts = mutable.Buffer.empty[FunProd]
  val funConssWithSrcs = mutable.Buffer.empty[FunCons]
  
  val functionEffectVars = LinkedHashMap.empty[ConcreteId[FunId], OptEffVar]
  val callEffectVars = LinkedHashMap.empty[ConcreteId[CallId], OptEffVar]
  
  // * Used for logging and for avoiding double registration into the buffers above.
  private val registered: mutable.Set[Strat] = MutSet.empty
  
  private def register(strat: Strat): Unit = strat match
    case p: FunProd =>
      if p.instantiationId.isDefined then functionEffectVars(p.concreteId) = p.effect
      if p.dsts.nonEmpty && registered.add(p) then funProdsWithDsts += p
      register(p.res) // for curried functions
    case c: FunCons =>
      if c.instantiationId.isDefined then callEffectVars(c.concreteId) = c.effect
      if c.srcs.nonEmpty && registered.add(c) then funConssWithSrcs += c
    case c: Ctor =>
      if c.dsts.nonEmpty && registered.add(c) then ctorProdsWithDsts += c
    case d: CtorCons =>
      if d.srcs.nonEmpty && registered.add(d) then ctorConssWithSrcs += d
    case _ => ()
  
  private def addCtorDst(c: Ctor, d: CtorCons | MarkerConsStrat): Unit =
    if c.dsts.add(d) && c.dsts.size == 1 then register(c)
  private def addDtorSrc(d: CtorCons, p: Ctor | MarkerProdStrat): Unit =
    if d.srcs.add(p) && d.srcs.size == 1 then register(d)
  private def addFunDst(p: FunProd, c: FunCons | MarkerConsStrat): Unit =
    if p.dsts.add(c) && p.dsts.size == 1 then register(p)
  private def addFunSrc(c: FunCons, p: FunProd | MarkerProdStrat): Unit =
    if c.srcs.add(p) && c.srcs.size == 1 then register(c)
  
  /** Whether instances of `cls` may have the fields of `ancestor` through inheritance.
    * A class whose parent chain is not known is assumed to possibly inherit them.
    * TODO: cache inheritance set in header object to avoid retraversals, here and elsewhere (eg erased types). */
  private def mayInheritFields(cls: CtorCls, ancestor: CtorCls): Bool = (cls, ancestor) match
    case (cls: ClassLikeSymbol, ancestor: ClassLikeSymbol) =>
      def go(cur: ClassLikeSymbol, seen: Set[ClassLikeSymbol]): Bool =
        cur.irClassHeader.fold(ClassHeader.Parent.Unknown)(_.parent) match
          case ClassHeader.Parent.Unknown => true
          case ClassHeader.Parent.Root => false
          case ClassHeader.Parent.Known(parent) => parent.asClsOrMod match
            case S(parent) => (parent is ancestor) || !seen(parent) && go(parent, seen + parent)
            case N => true
      go(cls, Set(cls))
    case _ => false
  
  // A selection in a matching arm can only see values that passed that
  // pattern if its receiver still denotes the matched value. An explicit
  // field owner alone performs no JavaScript type check.
  private def checkedByPattern(sel: FieldSel): Bool = sel.exprId.getResult match
    case TrackableSelect(from @ Value.SimpleRef(sym: LocalVarSymbol), _, owner)
        if !preAnalyzer.res.unstableScrutinees(sym) =>
      preAnalyzer.res.getEnclosingMatchesForSel(sel.exprId).exists: (scrut, pattern) =>
        pattern.contains(owner) && from === scrut.getResult
    case _ => false

  object AllUpperBounds extends
    SccAnalysis.NoopHandling[ValVar]
    with SccAnalysis.CachingComputedNodeValue[ValVar, collection.Set[ValCons]]:
      
      protected def successors(node: ValVar): IterableOnce[ValVar] =
        node.upperBounds.iterator.collect:
          case v: ValVar => v
      
      protected def computeValuePerScc(members: Ls[ValVar], sccId: Int): collection.Set[ValCons] =
        val res = MutSet.empty[ValCons]
        for
          m <- members
          ub <- m.upperBounds
        do ub match
          case v: ValVar => res.addAll(computed.getOrElse(v, Nil))
          case _ => res.add(ub)
        res
      
      def apply(lb: ValVar): collection.Set[ValCons] = computed.get(lb) match
        case S(res) => res
        case N =>
          query(lb)
          computed(lb)
    
  
  private def logNonAffineSyms(stratVars: => Iterable[ValVar]): Unit =
    tl.scoped(FlowAnalysis.TraceScope.NonAffineSyms):
      if tl.isTracing then
        given ShowCfg = ShowCfg.internal
        tl.log(">>> non-affine syms >>>")
        val outputRes =
          for
            stratVar <- stratVars
            if AllUpperBounds(stratVar).contains(NonAffine)
          yield summon[SymbolPrinter].printSymbol(stratVar)
        for nonAffine <- outputRes.toSortedSet do
          tl.log(nonAffine)
        tl.log("<<< non-affine syms <<<")
  
  private def logAccumulatorSyms(stratVars: => Iterable[ValVar]): Unit =
    tl.scoped(FlowAnalysis.TraceScope.AccumulatorSym):
      if tl.isTracing then
        given ShowCfg = ShowCfg.internal
        tl.log(">>> accumulator syms >>>")
        def showAccumulatorSym(stratVar: ValVar): Opt[Str] =
          AllUpperBounds(stratVar)
            .collectFirst:
              case pAcc: PossibleAccumulator if pAcc.s is stratVar => stratVar
              case iPrm: IntoParam if iPrm.s is stratVar => stratVar
            .map(summon[SymbolPrinter].printSymbol)
        val outputRes =
          for
            stratVar <- stratVars
            if AllUpperBounds(stratVar).contains(Accumulator)
            accumulatorSym <- showAccumulatorSym(stratVar)
          yield accumulatorSym
        for accumulator <- outputRes.toSortedSet do
          tl.log(accumulator)
        tl.log("<<< accumulator syms <<<")
  
  def solve(): Unit =
    scope.strategies.foreach(register)
    
    // An unsupported operation may inspect its operand and supply an
    // arbitrary result. Both endpoints must also stay out of fusion.
    def opaque(value: ValProd, operation: ValCons): Unit =
      handle(value, UnknownCons)
      handle(UnknownProd, operation)

    def recordRead(slot: MutableField): Unit =
      handle(FieldMutEff(slot.assigned), slot.writeEffect)

    def recordWrite(slot: MutableField, value: ValProd): Unit =
      handle(value, slot.assigned)
      handle(FieldSelEff(slot.assigned), slot.readEffect)

    def handle[Var <: Strat](prod: ProdStrat[Var], cons: ConsStrat[Var]): Unit =
      register(prod)
      register(cons)
      (prod, cons) match
      case (c: Ctor, r: Reach) =>
        for f <- c.fields do
          f.values.foreach(handle(_, r))
          f.slot.foreach: slot =>
            // The contents of a mutable slot can flow in both directions.
            val opposite = r.flip
            f.values.foreach(handle(_, opposite))
            if r.positive then
              handle(slot.readEffect, r.reachable)
              handle(slot.writeEffect, r.reachable)
      case (p: FunProd, r: Reach) =>
        // A callback can return a cell or access it when called. Passing
        // the callback a cell alone does not make that cell an input.
        val paramReach = r.flip
        p.params.foreach(handle(_, paramReach))
        p.restParam.foreach(handle(_, paramReach))
        handle(p.res, r)
        if r.positive then p.effect.foreach(handle(_, r.reachable))
      case (UnsafeEta, m: EffectMask) =>
        if m.body.lowerBounds(UnsafeEta) then handle(UnsafeEta, m.latent)
      case (e: FieldEffect, m: EffectMask) =>
        // A callback reading this slot can observe the body's write to it.
        // Match the slot, then preserve the body's read/write distinction.
        val read = FieldSelEff(e.field)
        val write = FieldMutEff(e.field)
        if m.reachable.lowerBounds(read) || m.reachable.lowerBounds(write) then
          if m.body.lowerBounds(read) then handle(read, m.latent)
          if m.body.lowerBounds(write) then handle(write, m.latent)
      case (c: Ctor, d: Dtor) =>
        addCtorDst(c, d)
        addDtorSrc(d, c)
      case (c: Ctor, d: FieldAccess) if c.ctor === d.owner || mayInheritFields(c.ctor, d.owner) =>
        c.lookupField(d.field) match
        case S(f) =>
          addCtorDst(c, d)
          addDtorSrc(d, c)
          d match
            case s: FieldSel =>
              f.values.foreach(handle(_, s.consVar))
              f.slot.foreach: slot =>
                recordRead(slot)
                s.effect.foreach(handle(slot.readEffect, _))
            case w: FieldMut => f.slot match
              case S(slot) =>
                recordWrite(slot, w.value)
                w.effect.foreach(handle(slot.writeEffect, _))
              case N => opaque(c, d) // A write to a frozen property can throw.
        case N => opaque(c, d) // An opaque parent may supply the field.
      case (_: Ctor, d: FieldSel) if checkedByPattern(d) => ()
      case (c: Ctor, d: FieldAccess) => opaque(c, d)
      case (p: FunProd, d: FieldAccess) => opaque(p, d)
      case (c: Ctor, call: FunCons) =>
        // An extra argument list can call the instance itself. Even an invalid
        // call observes the receiver and can throw.
        opaque(c, call)
      case (c: Ctor, UnknownCons) =>
        addCtorDst(c, UnknownCons)
        for f <- c.fields do
          f.values.foreach(handle(_, UnknownCons))
          f.slot.foreach: slot =>
            recordRead(slot)
            recordWrite(slot, UnknownProd)
      case (c: Ctor, NonAffine) =>
        addCtorDst(c, NonAffine)
        for f <- c.fields do f.values.foreach(handle(_, NonAffine))
      case (c: Ctor, Accumulator) =>
        addCtorDst(c, Accumulator)
        for f <- c.fields do handle(f.initial, Accumulator)
      case (c: Ctor, i: IntoParam) =>
        for f <- c.fields do handle(f.initial, i.s.asPossibleAccumulator)
      case (c: Ctor, p: PossibleAccumulator) =>
        for f <- c.fields do handle(f.initial, p)
      case (p: FunProd, c: FunCons) =>
        addFunDst(p, c)
        addFunSrc(c, p)
        val tracksAccumulator = collector.accumulatorTracking
        
        // Pair only supplied fixed arguments. The caller may omit optional
        // parameters, and extra arguments go to the rest parameter below.
        c.params.lazyZip(p.params).foreach: (argC, argP) =>
          handle(argC, argP)
          if tracksAccumulator then handle(argC, argP.asIntoParam)
        for
          restCons <- p.restParam
          arg <- c.params.drop(p.params.size)
        do
          handle(arg, restCons)
          if tracksAccumulator then handle(arg, restCons.asIntoParam)
        handle(p.res, c.res)
        // propagate effects
        p.effect.foreach: pe =>
          c.effect.foreach: ce => 
            handle(pe, ce)
      case (p: FunProd, UnknownCons) =>
        addFunDst(p, UnknownCons)
        for a <- p.params do handle(UnknownProd, a)
        p.restParam.foreach(r => handle(UnknownProd, r))
        handle(p.res, UnknownCons)
        // unknown code may call the function any number of times
        if collector.nonAffineTracking then handle(p.capturedVarUpperbound, NonAffine)
      case (p: FunProd, x@(NonAffine | Accumulator)) =>
        addFunDst(p, x)
        handle(p.capturedVarUpperbound, x)
      case (p: FunProd, i: IntoParam) =>
        handle(p.capturedVarUpperbound, i.s.asPossibleAccumulator)
      case (p: FunProd, c: PossibleAccumulator) =>
        handle(p.capturedVarUpperbound, c)
      // A match may receive an ordinary function as well as a constructor.
      // Replacing that match with a call would invoke the ordinary function.
      case ((_: FunProd) | UnknownProd, d: Dtor) =>
        addDtorSrc(d, UnknownProd)
      case (UnknownProd, d: FieldAccess) =>
        addDtorSrc(d, UnknownProd)
        d.effect.foreach(handle(UnsafeEta, _))
        d match
          case s: FieldSel => handle(UnknownProd, s.consVar)
          case w: FieldMut => handle(w.value, UnknownCons)
      case (UnknownProd, c: FunCons) =>
        addFunSrc(c, UnknownProd)
        c.receiver.foreach(handle(_, UnknownCons))
        for a <- c.params do handle(a, UnknownCons)
        handle(UnknownProd, c.res)
        // The conservative fallback.
        c.effect.foreach(ce => handle(UnsafeEta, ce))
      case (p: StratVar[?], c: StratVar[?]) =>
        if p.upperBounds.add(c) then
          for l <- p.lowerBounds do handle(l, c)
          for u <- c.upperBounds do u match
            // ! given p <: c and c <: u, it follows that p <: u, 
            // ! so skip handling the case p <: u.
            // ! this is an important optimization...
            case u: StratVar[?] if p.upperBounds.contains(u) => ()
            case u => handle(p, u)
      case (p: StratVar[?], c) => if p.upperBounds.add(c) then
        c match
          case pAcc: PossibleAccumulator if p is pAcc.s =>
            p.upperBounds.add(Accumulator)
            for l <- p.lowerBounds do handle(l, Accumulator)
          case _ => ()
        for l <- p.lowerBounds do handle(l, c)
      case (p, c: StratVar[?]) => if c.lowerBounds.add(p) then
        for u <- c.upperBounds do handle(p, u)
      case _ => () // ignore other cases
    end handle
    
    for c <- scope.constraints do handle(c.prod, c.cons)
  end solve
  
  def log(): Unit =
    lazy val stratVars =
      val inScope = MutSet.empty[ValVar]
      foreachStrategy:
        case v: ValVar => inScope += v
        case _ => ()
      // Select from this solver's graph while preserving the existing order of names.
      fState.stratVars.view.filter(inScope)
    logNonAffineSyms(stratVars)
    logAccumulatorSyms(stratVars)
  
  private def foreachStrategy(f: Strat => Unit): Unit =
    val visited = mutable.Set.empty[Strat]
    def visit(strat: Strat): Unit = if visited.add(strat) then
      f(strat)
      strat match
        case v: StratVar[?] =>
          v.lowerBounds.foreach(visit)
          v.upperBounds.foreach(visit)
        case p: FunProd =>
          p.params.foreach(visit)
          p.restParam.foreach(visit)
          visit(p.res)
          visit(p.capturedVarUpperbound)
          p.effect.foreach(visit)
          p.dsts.foreach(visit)
        case c: FunCons =>
          c.params.foreach(visit)
          c.receiver.foreach(visit)
          visit(c.res)
          c.effect.foreach(visit)
          c.srcs.foreach(visit)
        case c: Ctor =>
          for f <- c.fields do
            f.values.foreach(visit)
            f.slot.foreach: slot =>
              visit(slot.readEffect)
              visit(slot.writeEffect)
          c.effect.foreach(visit)
          c.dsts.foreach(visit)
        case d: FieldAccess =>
          d match
            case s: FieldSel => visit(s.consVar)
            case w: FieldMut => visit(w.value)
          d.effect.foreach(visit)
          d.srcs.foreach(visit)
        case d: Dtor => d.srcs.foreach(visit)
        case e: FieldEffect => visit(e.field)
        case r: Reach => visit(r.reachable)
        case m: EffectMask =>
          visit(m.body)
          visit(m.reachable)
          visit(m.latent)
        case p: PossibleAccumulator => visit(p.s)
        case p: IntoParam => visit(p.s)
        case UnsafeEta | _: MarkerProdStrat | _: MarkerConsStrat => ()

    registered.foreach(visit)
    scope.strategies.foreach(visit)
    for c <- scope.constraints do
      visit(c.prod)
      visit(c.cons)
    
    if scope.forScc.isEmpty then
      collector.allRealCtors.foreach(visit)

  def assertConcrete(): Unit =
    foreachStrategy:
      case s: StratWithOrigin[?] =>
        assert(s.instantiationId.isDefined, "abstract strategy escaped its scheme")
      case _ => ()
    
  
end FlowConstraintSolver
