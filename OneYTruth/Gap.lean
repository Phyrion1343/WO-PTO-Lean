import OneYTruth.Gap.Supremum
import OneYTruth.Gap.Markers
import OneYTruth.Gap.Dynamic
import OneYTruth.Gap.Continuations
import OneYTruth.Gap.Certificates
import OneYTruth.Gap.Stages
import OneYTruth.Gap.BandJump
import OneYTruth.Gap.HullRead
import OneYTruth.Gap.GridIso
import OneYTruth.Gap.Mixed
import OneYTruth.Gap.Original
import OneYTruth.Gap.HistoryWindow
import OneYTruth.Gap.TupleCode
import OneYTruth.Gap.Operational
import OneYTruth.Gap.HeadStage
import OneYTruth.Gap.DiagramRows
import OneYTruth.Gap.HullClosure
import OneYTruth.Gap.HistoryPlace
import OneYTruth.Gap.HistoryRoom
import OneYTruth.Gap.AuxComplete
import OneYTruth.Gap.SegmentBound
import OneYTruth.Gap.PacketTail
import OneYTruth.Gap.Lower
import OneYTruth.Gap.AuxTransfer
import OneYTruth.Gap.AuxRankDef
import OneYTruth.Gap.NamePacket
import OneYTruth.Gap.CompRules
import OneYTruth.Gap.SetTreeClosure
import OneYTruth.Gap.AuxRecursor
import OneYTruth.Gap.SetTreeHistory
import OneYTruth.Gap.NameCopy
import OneYTruth.Gap.CompAnswer
import OneYTruth.Gap.CompTable
import OneYTruth.Gap.AuxClassCopy
import OneYTruth.Gap.CompTrace
import OneYTruth.Gap.CompLaw
import OneYTruth.Gap.SetTreeTransfer
import OneYTruth.Gap.NameCollapse
import OneYTruth.Gap.CompCompiler
import OneYTruth.Gap.AuxNoEnum
import OneYTruth.Gap.NameMargins
import OneYTruth.Gap.NameLargeSum
import OneYTruth.Gap.SetTreeLDescriptions
import OneYTruth.Gap.Exact
import OneYTruth.Gap.Conventions
import OneYTruth.Gap.GOne

/-!
# The Gap comparison

Original.sup_eq_omega identifies the supremum of the WO ordinals
of the positive finite thin Gap theories with the generated order type
of weak-magma ω-Y. The theory in Original.pto i has dimension i+1.
Original.strict_upper bounds each individual ordinal strictly below
the supremum. The cofinality proof uses a shift in dimension.
Original.one_y_lt_G1 supplies a separate strict lower bound at
dimension one. See OneYTruth/Gap/Exact.lean and OneYTruth/Gap/GOne.lean.
-/
#print axioms OmegaY.PTO.Gap.sup_of_runs
#print axioms OmegaY.PTO.Gap.fixed_and_sup
#print axioms OmegaY.PTO.Gap.Uniform.one_recursion
#print axioms OmegaY.PTO.Gap.Uniform.all_histories
#print axioms OmegaY.PTO.Gap.saturated
#print axioms OmegaY.PTO.Gap.two_cuts
#print axioms OmegaY.PTO.Gap.strong_fair
#print axioms OmegaY.PTO.Gap.Run.bound
#print axioms OmegaY.PTO.Gap.of_program
#print axioms OmegaY.PTO.Gap.History.Pass.compatible
#print axioms OmegaY.PTO.Gap.History.Search.coverage
#print axioms OneYTruth.Gap.Clock.Head.clock_lt
#print axioms OneYTruth.Gap.Clock.Head.history_lt
#print axioms OmegaY.PTO.Gap.Blocks.increasing
#print axioms OmegaY.PTO.Gap.Blocks.unroll
#print axioms OmegaY.PTO.Gap.Blocks.finite_cost
#print axioms OmegaY.PTO.Gap.union_spectrum
#print axioms OmegaY.PTO.Gap.standard_instances
#print axioms OmegaY.PTO.Gap.of_interleaving
#print axioms OmegaY.PTO.Gap.Markers.stage_strict
#print axioms OmegaY.PTO.Gap.fair_calibration
#print axioms OmegaY.PTO.Gap.Allocation.allocate
#print axioms OmegaY.PTO.Gap.Anchors.frame
#print axioms OmegaY.PTO.Gap.Anchors.Frame.static_reflect
#print axioms OmegaY.PTO.Gap.Dynamic.reenter
#print axioms OmegaY.PTO.Gap.Dynamic.descend
#print axioms OmegaY.PTO.Gap.Unpack.unpack_call
#print axioms OmegaY.PTO.Gap.Heap.closed
#print axioms OmegaY.PTO.Gap.Heap.single
#print axioms OmegaY.PTO.Gap.Heap.callback
#print axioms OmegaY.PTO.Gap.Heap.bound_and_resume
#print axioms OmegaY.PTO.Gap.Heap.Valid.lift_cell
#print axioms OmegaY.PTO.Gap.Heap.Overlay.merge
#print axioms OmegaY.PTO.Gap.Heap.Overlay.call
#print axioms OmegaY.PTO.Gap.Heap.Append.allocate
#print axioms OmegaY.PTO.Gap.Heap.Append.merged
#print axioms OmegaY.PTO.Gap.Prices.Grid.bounding
#print axioms OmegaY.PTO.Gap.Prices.guard_rename
#print axioms OmegaY.PTO.Gap.Continuations.compile
#print axioms OmegaY.PTO.Gap.Continuations.recursive_equation
#print axioms OmegaY.PTO.Gap.Rank.Code.initial
#print axioms OmegaY.PTO.Gap.Rank.Code.iso_invariant
#print axioms OmegaY.PTO.Gap.Rank.Family.recursion
#print axioms OmegaY.PTO.Gap.Refine.timed_recursion
#print axioms OmegaY.PTO.Gap.Tarski.Scheduled.build
#print axioms OmegaY.PTO.Gap.Tarski.truth_existsUnique
#print axioms OmegaY.PTO.Gap.Certificates.Data.check_iff
#print axioms OmegaY.PTO.Gap.Certificates.Data.Store.certified
#print axioms OmegaY.PTO.Gap.Certificates.standard_budget
#print axioms OmegaY.PTO.Gap.Challenge.Machine.Reached.round
#print axioms OmegaY.PTO.Gap.Challenge.Machine.wellFounded
#print axioms OmegaY.PTO.Gap.Challenge.fixed
#print axioms OmegaY.PTO.Gap.Heap.State.start
#print axioms OmegaY.PTO.Gap.Heap.State.reply
#print axioms OmegaY.PTO.Gap.Heap.State.Internal.law
#print axioms OmegaY.PTO.Gap.Heap.State.Program.bound
#print axioms OmegaY.PTO.Gap.Heap.State.comparison
#print axioms OmegaY.PTO.Gap.Heap.State.digits
#print axioms OmegaY.PTO.Gap.Heap.State.natural
#print axioms OmegaY.PTO.Gap.Single.one_strong
#print axioms OmegaY.PTO.Gap.Single.fixed
#print axioms OmegaY.PTO.Gap.Single.all
#print axioms OmegaY.PTO.Gap.Single.fixed_strong
#print axioms OmegaY.PTO.Gap.Single.all_strong
#print axioms OmegaY.PTO.Gap.Single.comparison
#print axioms OmegaY.PTO.Gap.Stages.exact_stage
#print axioms OmegaY.PTO.Gap.Stages.interleave
#print axioms OmegaY.PTO.Gap.Stages.with_notations
#print axioms OmegaY.PTO.Gap.Single.sandwich
#print axioms OmegaY.PTO.Gap.Single.jump
#print axioms OmegaY.PTO.Gap.Single.strict
#print axioms OmegaY.PTO.Gap.Single.replace_proof
#print axioms OmegaY.PTO.Gap.Single.finite_transfer
#print axioms OmegaY.PTO.Gap.Reduct.valid_iff
#print axioms OmegaY.PTO.Gap.Reduct.Frame.aca
#print axioms OmegaY.PTO.Gap.Reduct.objects
#print axioms OmegaY.PTO.Gap.Reduct.same_program
#print axioms OmegaY.PTO.Gap.Reduct.comparison
#print axioms OmegaY.PTO.Gap.Descent.declared_real
#print axioms OmegaY.PTO.Gap.Descent.strong_iff
#print axioms OmegaY.PTO.Gap.Descent.paper_induction
#print axioms OmegaY.PTO.Gap.Readback.Tower.back
#print axioms OmegaY.PTO.Gap.Readback.per_proof
#print axioms OmegaY.PTO.Gap.Readback.fixed_dimension
#print axioms OmegaY.PTO.Gap.Hull.cofinal
#print axioms OmegaY.PTO.Gap.InternalHull.firstDiff
#print axioms OmegaY.PTO.Gap.InternalHull.Closed.agreement
#print axioms OmegaY.PTO.Gap.InternalHull.Supply.codes
#print axioms OmegaY.PTO.Gap.NoEnum.noEnum_via_pairs
#print axioms OmegaY.PTO.Gap.GridIso.orderIso
#print axioms OmegaY.PTO.Gap.GridIso.clockIso
#print axioms OmegaY.PTO.Gap.GridIso.arithmetic_graphs
#print axioms OmegaY.PTO.Gap.Names.Candidates.solve
#print axioms OmegaY.PTO.Gap.Names.Table.equivalence
#print axioms OmegaY.PTO.Gap.Names.System.regular
#print axioms OmegaY.PTO.Gap.Names.System.check
#print axioms OmegaY.PTO.Gap.Thin.Matrix.absolute
#print axioms OmegaY.PTO.Gap.Thin.inside_iff
#print axioms OmegaY.PTO.Gap.Thin.Graph.Read.sentence
#print axioms OmegaY.PTO.Gap.Thin.boundary_iff
#print axioms OmegaY.PTO.Gap.Thin.Diagram.outer_axioms
#print axioms OmegaY.PTO.Gap.Thin.Delta.Graphs.frame
#print axioms OmegaY.PTO.Gap.Thin.Levels.history_iff
#print axioms OmegaY.PTO.Gap.Thin.Levels.history_slots
#print axioms OmegaY.PTO.Gap.Thin.Val.Domain.push
#print axioms OmegaY.PTO.Gap.Thin.Parse.Well.root
#print axioms OmegaY.PTO.Gap.Thin.Truth.local_exact
#print axioms OmegaY.PTO.Gap.Thin.Index.Iso.iff_represented
#print axioms OmegaY.PTO.Gap.Thin.GridFormula.IsGrid.asEquiv
#print axioms OmegaY.PTO.Gap.Thin.Check.layout_real
#print axioms OmegaY.PTO.Gap.Thin.presentations
#print axioms OmegaY.PTO.Gap.Thin.concrete
#print axioms OmegaY.PTO.Gap.Thin.order_iff
#print axioms OmegaY.PTO.Gap.Thin.Construction.back
#print axioms OmegaY.PTO.Gap.Thin.upper
#print axioms OmegaY.PTO.Gap.Thin.comparison
#print axioms OmegaY.PTO.Gap.Thin.bounds
#print axioms OmegaY.PTO.Gap.Thin.Chart.minimum
#print axioms OmegaY.PTO.Gap.Thin.Chart.codes
#print axioms OmegaY.PTO.Gap.Thin.Canonical.chart
#print axioms OmegaY.PTO.Gap.Thin.Canonical.natIso
#print axioms OmegaY.PTO.Gap.Thin.Image.graph
#print axioms OmegaY.PTO.Gap.Thin.Enumeration.head_bijection
#print axioms OmegaY.PTO.Gap.Thin.Enumeration.indexed
#print axioms OmegaY.PTO.Gap.Thin.Enumeration.localData
#print axioms OmegaY.PTO.Gap.Thin.Enumeration.original
#print axioms OmegaY.PTO.Gap.Thin.OldInduction.ozero
#print axioms OmegaY.PTO.Gap.Thin.OldInduction.osucc
#print axioms OmegaY.PTO.Gap.Thin.NatPlus.realize
#print axioms OmegaY.PTO.Gap.Thin.NatPlus.add_real
#print axioms OmegaY.PTO.Gap.Thin.NatPlus.mul_real
#print axioms OmegaY.PTO.Gap.Thin.PairGraph.pairing_real
#print axioms OmegaY.PTO.Gap.Thin.PairGraph.projection_graph
#print axioms OmegaY.PTO.Gap.Thin.PairGraph.projections
#print axioms OmegaY.PTO.Gap.KeyDecode.Numbers.slots
#print axioms OmegaY.PTO.Gap.KeyDecode.Numbers.zeroKey
#print axioms OmegaY.PTO.Gap.KeyDecode.Numbers.coord_less
#print axioms OmegaY.PTO.Gap.KeyDecode.Numbers.coord_bound
#print axioms OmegaY.PTO.Gap.KeyDecode.Numbers.reading
#print axioms OmegaY.PTO.Gap.Thin.EdgeCode.projections
#print axioms OmegaY.PTO.Gap.Thin.EdgeCode.read_query
#print axioms OmegaY.PTO.Gap.Thin.EdgeCode.encode
#print axioms OmegaY.PTO.Gap.Thin.HeadTest.correct
#print axioms OmegaY.PTO.Gap.Thin.HeadTest.head_binary
#print axioms OmegaY.PTO.Gap.Thin.HeadTest.compose
#print axioms OmegaY.PTO.Gap.Thin.HeadTest.mixed_iff
#print axioms OmegaY.PTO.Gap.Thin.Rows.readback
#print axioms OmegaY.PTO.Gap.Thin.Rows.input
#print axioms OmegaY.PTO.Gap.Thin.Rows.build
#print axioms OmegaY.PTO.Gap.Thin.Rows.original
#print axioms OmegaY.PTO.Gap.Thin.HeadRec.collect
#print axioms OmegaY.PTO.Gap.Thin.BareNumbers.numbers
#print axioms OmegaY.PTO.Gap.Thin.BareNumbers.induction
#print axioms OmegaY.PTO.Gap.Thin.BareNumbers.arithmetic
#print axioms OmegaY.PTO.Gap.Thin.BarePair.pairing
#print axioms OmegaY.PTO.Gap.Thin.Indexed.computed_step
#print axioms OmegaY.PTO.Gap.Thin.BareRun.program
#print axioms OmegaY.PTO.Gap.Thin.BareRun.rfind_eq
#print axioms OmegaY.PTO.Gap.Thin.BareRun.prec_succ
#print axioms OmegaY.PTO.Gap.Thin.BareRun.functional
#print axioms OmegaY.PTO.Gap.Thin.BareRun.total
#print axioms OmegaY.PTO.Gap.KitEval.raw
#print axioms OmegaY.PTO.Gap.KitEval.pa
#print axioms OmegaY.PTO.Gap.BareAppend.append
#print axioms OmegaY.PTO.Gap.Thin.KitInd.induction
#print axioms OmegaY.PTO.Gap.Thin.KitLaw.law
#print axioms OmegaY.PTO.Gap.Thin.TestGraphs.graphs
#print axioms OmegaY.PTO.Gap.Thin.BareRun.Named.arithmetic
#print axioms OmegaY.PTO.Gap.Thin.BareRun.Named.frame
#print axioms OmegaY.PTO.Gap.Thin.NamedTests.valid_iff
#print axioms OmegaY.PTO.Gap.Thin.Defined.remove_core
#print axioms OmegaY.PTO.Gap.Thin.Defined.lower
#print axioms OmegaY.PTO.Gap.Thin.TestExtension.conservative
#print axioms OmegaY.PTO.Gap.Thin.Eliminate.tr_iff
#print axioms OmegaY.PTO.Gap.Thin.Eliminate.same_pto
#print axioms OmegaY.PTO.Gap.Thin.Eliminate.wo_valid
#print axioms OmegaY.PTO.Gap.Thin.TupleCode.arrays
#print axioms OmegaY.PTO.Gap.Thin.Val.domain_iff_local
#print axioms OmegaY.PTO.Gap.Thin.Val.domain_absolute
#print axioms OmegaY.PTO.Gap.Thin.Parse.well_absolute
#print axioms OmegaY.PTO.Gap.Thin.Truth.row_absolute
#print axioms OmegaY.PTO.Gap.Thin.Truth.history_absolute
#print axioms OmegaY.PTO.Gap.Thin.Truth.row_unique
#print axioms OmegaY.PTO.Gap.Thin.Levels.History.unique
#print axioms OmegaY.PTO.Gap.Thin.Levels.History.Past.finish
#print axioms OmegaY.PTO.Gap.Thin.Parse.Window.history_absolute
#print axioms OmegaY.PTO.Gap.Declared.well
#print axioms OmegaY.PTO.Gap.Declared.induction
#print axioms OmegaY.PTO.Gap.Declared.Order.bound
#print axioms OmegaY.PTO.Gap.Declared.Order.agreement
#print axioms OmegaY.PTO.Gap.Declared.back
#print axioms OmegaY.PTO.Gap.Declared.strict
#print axioms OmegaY.PTO.Gap.Declared.bounds
#print axioms OmegaY.PTO.Gap.Original.proves_iff
#print axioms OmegaY.PTO.Gap.Original.valid_wo
#print axioms OmegaY.PTO.Gap.Original.comparison
#print axioms OmegaY.PTO.Gap.Thin.SetRank.collapse
#print axioms OmegaY.PTO.Gap.Thin.RankTransfer.induction
#print axioms OmegaY.PTO.Gap.Thin.PairLex.Segment.less
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.strict
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.refine_lt
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.recursion
#print axioms OmegaY.PTO.Gap.Thin.DiagramCode.close
#print axioms OmegaY.PTO.Gap.Thin.HullClosure.codes
#print axioms OmegaY.PTO.Gap.Thin.Levels.History.Step.past
#print axioms OmegaY.PTO.Gap.Thin.Levels.History.Past.pack
#print axioms OmegaY.PTO.Gap.Thin.Parse.Inside.room_syntax
#print axioms OmegaY.PTO.Gap.Original.program
#print axioms OmegaY.PTO.Gap.Original.by_compiler
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.all
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.tail
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.before_row
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.finite_op
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.decode
#print axioms OmegaY.PTO.Gap.Thin.PacketTower.covered
#print axioms OmegaY.PTO.Gap.Aux.complete
#print axioms OmegaY.PTO.Gap.Aux.Refute.sound
#print axioms OmegaY.PTO.Gap.Aux.finite_refutation
#print axioms OmegaY.PTO.Gap.Original.from_cuts
#print axioms OmegaY.PTO.Gap.Thin.RowRec.schedule
#print axioms OmegaY.PTO.Gap.Thin.RowRec.rows
#print axioms OmegaY.PTO.Gap.Thin.HullCatalog.listings
#print axioms OmegaY.PTO.Gap.Thin.HullCatalog.segments
#print axioms OmegaY.PTO.Gap.Original.bounded
#print axioms OmegaY.PTO.Gap.Original.lower_witness
#print axioms OmegaY.PTO.Gap.Original.seed_le
#print axioms OmegaY.PTO.Gap.Original.omega_le_sup
#print axioms OmegaY.PTO.Gap.Original.of_upper
#print axioms OmegaY.PTO.Gap.Aux.transfer
#print axioms OmegaY.PTO.Gap.Aux.comparison
#print axioms OmegaY.PTO.Gap.Aux.Good.least
#print axioms OmegaY.PTO.Gap.Aux.Good.bound
#print axioms OmegaY.PTO.Gap.Aux.Class.separate
#print axioms OmegaY.PTO.Gap.Aux.Ranking.rule
#print axioms OmegaY.PTO.Gap.Aux.Ranking.descend
#print axioms OmegaY.PTO.Gap.Aux.Ranking.strict
#print axioms OmegaY.PTO.Gap.Aux.Ranking.graph
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.Model.present
#print axioms OmegaY.PTO.Gap.Aux.Good.recursion
#print axioms OmegaY.PTO.Gap.Aux.Joint.equation
#print axioms OmegaY.PTO.Gap.Aux.Joint.independent
#print axioms OmegaY.PTO.Gap.Aux.Script.correct
#print axioms OmegaY.PTO.Gap.Aux.Script.equation
#print axioms OmegaY.PTO.Gap.Aux.Script.recursor
#print axioms OmegaY.PTO.Gap.Aux.Script.row_def
#print axioms OmegaY.PTO.Gap.SetTree.Build.history
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.Model.present_copy
#print axioms OmegaY.PTO.Gap.Aux.Copy.agrees
#print axioms OmegaY.PTO.Gap.Aux.Copy.placement
#print axioms OmegaY.PTO.Gap.Aux.Tower.HeadClass.placed
#print axioms OmegaY.PTO.Gap.Aux.Tower.basic
#print axioms OmegaY.PTO.Gap.Aux.Compare.Other.agreement
#print axioms OmegaY.PTO.Gap.Comp.Numeric.arithmetic
#print axioms OmegaY.PTO.Gap.Comp.Numeric.natInd
#print axioms OmegaY.PTO.Gap.Comp.Numeric.target
#print axioms OmegaY.PTO.Gap.Comp.Numeric.Live.trace
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.Model.ranked
#print axioms OmegaY.PTO.Gap.Comp.Setup.laws
#print axioms OmegaY.PTO.Gap.Comp.Setup.recursion
#print axioms OmegaY.PTO.Gap.Comp.Setup.convert
#print axioms OmegaY.PTO.Gap.Aux.compiles
#print axioms OmegaY.PTO.Gap.Aux.Tower.HeadClass.noEnum
#print axioms OmegaY.PTO.Gap.Aux.Script.reads
#print axioms OmegaY.PTO.Gap.Aux.Script.Timed.solution
#print axioms OmegaY.PTO.Gap.Aux.Script.interpret
#print axioms OmegaY.PTO.Gap.Aux.Script.comparison_of_processes
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.NameEval.certificate
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule.Solves.computes
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule.elementary
#print axioms OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule.promotes
#print axioms OmegaY.PTO.Gap.Original.comparison_unconditional
#print axioms OmegaY.PTO.Gap.Original.upper
#print axioms OmegaY.PTO.Gap.Original.strict_upper
#print axioms OmegaY.PTO.Gap.Original.sup_eq_omega
#print axioms OmegaY.PTO.Gap.Original.declared_sup_eq_omega
#print axioms OmegaY.PTO.Gap.Original.primitive_witness
#print axioms OmegaY.PTO.Gap.Original.total_sup
#print axioms OmegaY.PTO.Gap.Original.primitive_sup
#print axioms OmegaY.PTO.Gap.Original.positive_sup
#print axioms OmegaY.PTO.Gap.Original.dimension_bounds
#print axioms OmegaY.PTO.Gap.Original.one_y_le_G3
#print axioms OmegaY.PTO.Gap.Original.G1_lt_omega
#print axioms OmegaY.PTO.Gap.Thin.GOne.tail
#print axioms OmegaY.PTO.Gap.Thin.GOne.tables
#print axioms OmegaY.PTO.Gap.Thin.GOneRead.witness
#print axioms OmegaY.PTO.Gap.GOneCalc.block_induction
#print axioms OmegaY.PTO.Gap.GOneSum.lower
#print axioms OmegaY.PTO.Gap.Original.G1_pairs
#print axioms OmegaY.PTO.Gap.Original.G1_witness
#print axioms OmegaY.PTO.Gap.Original.one_y_lt_primitive_G1
#print axioms OmegaY.PTO.Gap.Original.one_y_lt_G1
#print axioms OmegaY.PTO.Gap.Original.G1_interval
#print axioms OmegaY.PTO.Gap.Original.seed_lt_G1
