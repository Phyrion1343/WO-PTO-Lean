import TBMS.Native
import Mathlib.Order.RelClasses

/-! Strictness and transitivity for the recursive TBMS comparator. -/
namespace TBMS.Native

def columnCmp (a b : Column) : Ordering := lexRun a.comparators b.entries
def entryCmp (a b : Entry) : Ordering :=
  match compare a.1 b.1 with
  | .eq => cmp a.2 b.2
  | d => d

theorem expr_comparators (a : Expr) : a.comparators = a.columns.map columnCmp := by
  match a with
  | .nil => rfl
  | .snoc xs c =>
    simp [Expr.comparators, Expr.columns, expr_comparators xs]
    rfl

theorem column_comparators (a : Column) : a.comparators = a.entries.map entryCmp := by
  match a with
  | .nil => rfl
  | .snoc xs v h =>
    simp [Column.comparators, Column.entries, column_comparators xs]
    rfl

private theorem recover_columns (a : Expr) : Expr.ofColumns a.columns = a := by
  match a with
  | .nil => rfl
  | .snoc p c =>
    change ((p.columns ++ [c]).foldl _ _) = _
    rw [List.foldl_append]
    exact congrArg (fun q => Expr.snoc q c) (recover_columns p)

private theorem recover_entries (a : Column) : Column.ofEntries a.entries = a := by
  match a with
  | .nil => rfl
  | .snoc p v h =>
    change ((p.entries ++ [(v,h)]).foldl _ _) = _
    rw [List.foldl_append]
    exact congrArg (fun q => Column.snoc q v h) (recover_entries p)

private def listCmp (f : α → α → Ordering) (a b : List α) := lexRun (a.map f) b
private def EqAt (f : α → α → Ordering) (a : α) := ∀ b, f a b = .eq ↔ a = b
private def TransAt (f : α → α → Ordering) (a : α) := ∀ b c,
  f a b = .lt → f b c = .lt → f a c = .lt

private theorem list_eq_at (f : α → α → Ordering) (xs : List α)
    (good : ∀ x ∈ xs, EqAt f x) : EqAt (listCmp f) xs := by
  induction xs with
  | nil =>
    intro b
    cases b <;> simp [listCmp, lexRun]
  | cons x xs ih =>
    have hx := good x (by simp)
    have ht := ih (fun a ha => good a (by simp [ha]))
    intro b
    cases b with
    | nil => simp [listCmp, lexRun]
    | cons y ys =>
      change (match f x y with | .eq => listCmp f xs ys | d => d) = .eq ↔ _
      rw [List.cons.injEq, ← hx y, ← ht ys]
      cases f x y <;> simp

private theorem expr_eq_of_children (a : Expr)
    (good : ∀ c ∈ a.columns, EqAt columnCmp c) : EqAt cmp a := by
  intro b
  have h := list_eq_at columnCmp a.columns good b.columns
  simp only [cmp, expr_comparators, listCmp] at h ⊢
  exact h.trans ⟨fun e => by simpa only [recover_columns] using congrArg Expr.ofColumns e,
    congrArg Expr.columns⟩

private theorem column_eq_of_children (a : Column)
    (good : ∀ e ∈ a.entries, EqAt entryCmp e) : EqAt columnCmp a := by
  intro b
  have h := list_eq_at entryCmp a.entries good b.entries
  simp only [columnCmp, column_comparators, listCmp] at h ⊢
  exact h.trans ⟨fun e => by simpa only [recover_entries] using congrArg Column.ofEntries e,
    congrArg Column.entries⟩

private theorem entry_eq_of_height (v : Nat) (h : Expr) (good : EqAt cmp h) :
    EqAt entryCmp (v,h) := by
  rintro ⟨w,k⟩
  by_cases hv : v = w
  · subst w
    simpa [entryCmp] using good k
  · cases e : compare v w <;> simp_all [entryCmp]

mutual
  private theorem columns_eq_at (a : Expr) : ∀ c ∈ a.columns, EqAt columnCmp c := by
    match a with
    | .nil => simp [Expr.columns]
    | .snoc p c =>
      simp only [Expr.columns, List.mem_append, List.mem_singleton]
      rintro d (hd | rfl)
      · exact columns_eq_at p d hd
      · exact column_eq_of_children d (entries_eq_at d)

  private theorem entries_eq_at (a : Column) : ∀ e ∈ a.entries, EqAt entryCmp e := by
    match a with
    | .nil => simp [Column.entries]
    | .snoc p v h =>
      simp only [Column.entries, List.mem_append, List.mem_singleton]
      rintro e (he | rfl)
      · exact entries_eq_at p e he
      · exact entry_eq_of_height v h (expr_eq_of_children h (columns_eq_at h))
end

theorem cmp_eq_iff (x y : Expr) : cmp x y = .eq ↔ x = y := expr_eq_of_children x (columns_eq_at x) y

theorem verticalCmp_eq_iff (x y : Vertical) : verticalCmp x y = .eq ↔ x = y :=
  list_eq_at cmp x (fun a _ => cmp_eq_iff a) y

theorem columnCmp_eq_iff (x y : Column) : columnCmp x y = .eq ↔ x = y :=
  column_eq_of_children x (entries_eq_at x) y

private theorem list_trans_at (f : α → α → Ordering) (eq_at : ∀ a, EqAt f a)
    (xs : List α) (good : ∀ x ∈ xs, TransAt f x) : TransAt (listCmp f) xs := by
  induction xs with
  | nil =>
    intro b c hab hbc
    cases b <;> cases c <;> simp_all [listCmp, lexRun]
  | cons x xs ih =>
    have hx := good x (by simp)
    have ht := ih (fun a ha => good a (by simp [ha]))
    intro b c hab hbc
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs =>
        change (match f x y with | .eq => listCmp f xs ys | d => d) = .lt at hab
        change (match f y z with | .eq => listCmp f ys zs | d => d) = .lt at hbc
        change (match f x z with | .eq => listCmp f xs zs | d => d) = .lt
        cases exy : f x y with
        | gt => simp [exy] at hab
        | eq =>
          obtain rfl := (eq_at x y).mp exy
          cases exz : f x z <;> simp_all [ht ys zs]
        | lt =>
          cases eyz : f y z with
          | gt => simp [eyz] at hbc
          | lt => simp [hx y z exy eyz]
          | eq =>
            obtain rfl := (eq_at y z).mp eyz
            simp [exy]

private theorem expr_trans_of_children (a : Expr)
    (good : ∀ c ∈ a.columns, TransAt columnCmp c) : TransAt cmp a := by
  intro b c
  have h := list_trans_at columnCmp (fun t => column_eq_of_children t (entries_eq_at t))
    a.columns good b.columns c.columns
  simpa only [cmp, expr_comparators, listCmp] using h

private theorem column_trans_of_children (a : Column)
    (good : ∀ e ∈ a.entries, TransAt entryCmp e) : TransAt columnCmp a := by
  intro b c
  have h := list_trans_at entryCmp (fun e => entry_eq_of_height e.1 e.2 (cmp_eq_iff e.2))
    a.entries good b.entries c.entries
  simpa only [columnCmp, column_comparators, listCmp] using h

private theorem entry_trans_of_height (v : Nat) (h : Expr) (good : TransAt cmp h) :
    TransAt entryCmp (v,h) := by
  rintro ⟨w,k⟩ ⟨z,l⟩
  rcases Nat.lt_trichotomy v w with e | rfl | e
  · rcases Nat.lt_trichotomy w z with d | rfl | d
    · simp [entryCmp, Nat.compare_eq_lt.mpr (Nat.lt_trans e d)]
    · simp [entryCmp, Nat.compare_eq_lt.mpr e]
    · simp [entryCmp, Nat.compare_eq_gt.mpr d]
  · rcases Nat.lt_trichotomy v z with d | rfl | d
    · simp [entryCmp, Nat.compare_eq_lt.mpr d]
    · simpa [entryCmp] using good k l
    · simp [entryCmp, Nat.compare_eq_gt.mpr d]
  · simp [entryCmp, Nat.compare_eq_gt.mpr e]

mutual
  private theorem columns_trans_at (a : Expr) : ∀ c ∈ a.columns, TransAt columnCmp c := by
    match a with
    | .nil => simp [Expr.columns]
    | .snoc p c =>
      simp only [Expr.columns, List.mem_append, List.mem_singleton]
      rintro d (hd | rfl)
      · exact columns_trans_at p d hd
      · exact column_trans_of_children d (entries_trans_at d)

  private theorem entries_trans_at (a : Column) : ∀ e ∈ a.entries, TransAt entryCmp e := by
    match a with
    | .nil => simp [Column.entries]
    | .snoc p v h =>
      simp only [Column.entries, List.mem_append, List.mem_singleton]
      rintro e (he | rfl)
      · exact entries_trans_at p e he
      · exact entry_trans_of_height v h (expr_trans_of_children h (columns_trans_at h))
end

def ExprLt (x y : Expr) : Prop := cmp x y = .lt

instance : Std.Irrefl ExprLt where
  irrefl x h := by simp [ExprLt, (cmp_eq_iff x x).mpr rfl] at h

instance : IsTrans Expr ExprLt where
  trans a b c := expr_trans_of_children a (columns_trans_at a) b c

end TBMS.Native

