import TBMS.RowCarriers
import TBMS.ProfileOrder

/-! Native comparison through a common physical prefix and through the
recursive principal-height branch, for arbitrary certified ordinal heights. -/
namespace TBMS.Native

open TBMS.Bands

private theorem lexRun_prefix (f : α → α → Ordering) (self : ∀ x, f x x = .eq)
    (p a b : List α) :
    lexRun ((p ++ a).map f) (p ++ b) = lexRun (a.map f) b := by
  induction p with
  | nil => rfl
  | cons x p ih => simpa only [List.cons_append,List.map_cons,lexRun,self] using ih

private theorem entryCmp_self (e : Entry) : entryCmp e e = .eq := by simp [entryCmp,cmp_eq_iff]

theorem columns_foldl (cs : List Column) (p : Expr) :
    (cs.foldl Expr.snoc p).columns = p.columns ++ cs := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih => simp [ih,Expr.columns,List.append_assoc]

theorem entries_fold (v : Nat) (hs : List Expr) (c : Column) :
    (hs.foldl (fun acc h => acc.snoc v h) c).entries = c.entries ++ hs.map (fun h => (v,h)) := by
  induction hs generalizing c with
  | nil => simp
  | cons h hs ih => simp [ih,Column.entries,List.append_assoc]

theorem lt_after_prefix (p : Expr) {a b : Column} (tail : List Column)
    (h : columnCmp a b = .lt) : ExprLt (tail.foldl Expr.snoc (p.snoc a)) (p.snoc b) := by
  unfold ExprLt cmp
  rw [expr_comparators,columns_foldl,Expr.columns,Expr.columns,List.append_assoc]
  rw [lexRun_prefix _ (fun c => (columnCmp_eq_iff c c).mpr rfl)]
  simp [lexRun,h]

theorem prefix_lt_snoc (p : Expr) (c : Column) : ExprLt p (p.snoc c) := by
  unfold ExprLt cmp
  rw [expr_comparators,Expr.columns]
  simpa only [List.append_nil,List.map_nil,lexRun] using
    lexRun_prefix _ (fun x => (columnCmp_eq_iff x x).mpr rfl) p.columns [] [c]

private theorem height_le_sum (M : HeightModel) {k : Expr} {vs : Vertical} (hk : k ∈ vs) :
    M.height k ≤ wordHeight M vs := by
  induction vs with
  | nil => cases hk
  | cons h hs ih =>
    rcases List.mem_cons.mp hk with rfl | tail
    · exact le_self_add
    · exact (ih tail).trans le_add_self

theorem decreased_height_cmp {M : HeightModel} (adm : Admissible M) {h : Expr}
    (hh : M.admits h) (c : HeightCuts M h (adm.accessible h hh)) {n : Nat} {k : Expr}
    (mem : k ∈ toVertical (c.child n)) : cmp k h = .lt := by
  have spec := M.comparison k h (c.certified n k mem) hh
  have lt := (height_le_sum M mem).trans_lt ((cut_below c n).trans_eq (adm.faithful h hh).symm)
  cases e : cmp k h <;> simp_all [lt_asymm]

theorem limit_child_decreases {M : HeightModel} (adm : Admissible M) (p : Expr)
    (prev : Column) (v : Nat) {h : Expr} (hh : M.admits h) (hne : h ≠ one)
    (n : Nat) {out : Expr} (fs_eq : fs (p.snoc (prev.snoc v h)) n = some out) :
    ExprLt out (p.snoc (prev.snoc v h)) := by
  obtain ⟨c⟩ := adm.cuts h hh hne
  have isone : isOne h = false := by
    cases h with
    | nil => rfl
    | snoc q d => cases q <;> cases d <;> first | rfl | exact (hne rfl).elim
  rw [fs, if_neg (by simp [isone]), c.fs_eq] at fs_eq
  obtain rfl : replaceHeight p prev v (c.child n) = out := Option.some.inj fs_eq
  apply lt_after_prefix p (tail := [])
  unfold columnCmp
  rw [column_comparators, entries_fold, Column.entries, lexRun_prefix _ entryCmp_self]
  cases vs : toVertical (c.child n) with
  | nil => exact (c.nonempty n vs).elim
  | cons k ks =>
    have hk := decreased_height_cmp adm hh c (n := n) (k := k) (by simp [vs])
    simp [lexRun,entryCmp,hk]

end TBMS.Native
