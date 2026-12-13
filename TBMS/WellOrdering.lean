import TBMS.StageInduction
import TBMS.BandsCopyStorage

/-! Unconditional well-ordering for the standard terms generated from
the original TBMS endpoint, with the literal recursive comparison. -/
namespace TBMS

open TBMS.Native TBMS.Bands TBMS.Geometry

theorem native_copyStorage {M : HeightModel} (adm : Admissible M) : CopyStorage M :=
  copyStorage_of_ordered adm (fun dom spec i hi w =>
    spec.copy_ordered dom.storage dom.unit i hi (w+1) (Nat.zero_lt_succ w))

theorem native_stage_order (n : Nat) : StageOrder n :=
  stages_of_copyStorage (fun _ adm => native_copyStorage adm) n

/-- Arbitrary sequences of finite index choices terminate from the native endpoint. -/
theorem limit_accessible : Acc Step .limit :=
  limit_acc_iff.mpr (fun n => (native_stage_order n).accessible)

theorem no_infinite_expansion (states : Nat → Node) (start : states 0 = .limit) :
    ¬ ∀ i, Step (states (i+1)) (states i) := by
  intro edges
  have stop {x : Node} (a : Acc Step x) : ∀ i, states i = x → False := by
    induction a with
    | intro p _ ih =>
      intro i eqn
      exact ih (states (i+1)) (eqn ▸ edges i) (i+1) rfl
  exact stop limit_accessible 0 start

/-- The original expanding algorithm has a result at every finite index
on a standard term. The empty term has no outgoing step. -/
theorem total_on_standard : TotalOnStandard :=
  fun x hx n => generated_fs_defined x hx.to_reflTransGen n

theorem standard_accessible {x : Expr} (hx : Standard x) : Acc FiniteStep x :=
  finite_acc_iff.mpr (limit_accessible.inv_of_transGen hx)

theorem standard_comparison_iff_reachable (x y : StandardExpr) :
    ExprLt x.val y.val ↔ Relation.TransGen FiniteStep x.val y.val :=
  standard_lt_iff_path_of_stages native_stage_order x y

/-- Strict lexicographic comparison of the actual stored expressions is a
well-order on the generated standard domain. -/
theorem standard_wellOrder : IsWellOrder StandardExpr (fun x y => ExprLt x.val y.val) :=
  standard_isWellOrder_of_stages native_stage_order

end TBMS
