import TBMS.Comparison
import TBMS.GeneratedOrder

/-! The actual endpoint, its finite towers, and the generated domain. In the
stage reduction the quantified stages have unbounded finite depth. -/
namespace TBMS.Native

open Relation TBMS

def FiniteStep (c p : Expr) : Prop := Step (.finite c) (.finite p)

def Standard (x : Expr) : Prop := TransGen Step (.finite x) .limit

def StandardExpr := {x : Expr // Standard x}

theorem tower_nonempty (n : Nat) : tower n ≠ .nil := by cases n <;> simp [tower, one, liftHeight]

theorem tower_zero_edge (n : Nat) : FiniteStep (tower n) (tower (n+1)) :=
  .finite _ _ 0 (tower_nonempty _) (fs_tower_succ_zero n)

theorem tower_reachable {j k : Nat} (h : j ≤ k) : ReflTransGen FiniteStep (tower j) (tower k) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.tail (tower_zero_edge _)

theorem finite_of_nodePath {x y : Expr} (h : ReflTransGen Step (.finite x) (.finite y)) :
    ReflTransGen FiniteStep x y := by
  generalize eqn : Node.finite y = t at h
  induction h generalizing y with
  | refl => cases eqn; exact .refl
  | tail _ hs ih =>
    subst_vars
    cases hs with
    | finite _ b n hn hb => exact (ih rfl).tail (.finite _ b n hn hb)

theorem standard_iff_tower_path {x : Expr} :
    Standard x ↔ ∃ n, ReflTransGen FiniteStep x (tower n) := by
  constructor
  · intro h
    obtain ⟨t, ht, edge⟩ := TransGen.tail'_iff.mp h
    cases edge with
    | limit n => exact ⟨n, finite_of_nodePath ht⟩
  · rintro ⟨n, path⟩
    exact TransGen.tail' (path.lift Node.finite (fun _ _ h => h)) (.limit n)

theorem tower_common {x y : Expr} (hx : Standard x) (hy : Standard y) :
    ∃ k, ReflTransGen FiniteStep x (tower k) ∧ ReflTransGen FiniteStep y (tower k) := by
  obtain ⟨i, hi⟩ := standard_iff_tower_path.mp hx
  obtain ⟨j, hj⟩ := standard_iff_tower_path.mp hy
  exact ⟨max i j, hi.trans (tower_reachable (Nat.le_max_left ..)),
    hj.trans (tower_reachable (Nat.le_max_right ..))⟩

theorem finite_acc_iff {x : Expr} : Acc FiniteStep x ↔ Acc Step (.finite x) := by
  constructor
  · intro h
    induction h with
    | intro a _ ih =>
      constructor
      intro n hn
      cases hn with
      | finite _ b i hn he => exact ih b (.finite _ _ i hn he)
  · exact InvImage.accessible Node.finite

theorem limit_acc_iff : Acc Step .limit ↔ ∀ n, Acc FiniteStep (tower n) := by
  constructor
  · exact fun h n => finite_acc_iff.mpr (h.inv (.limit n))
  · intro h
    constructor
    intro x hx
    cases hx with
    | limit n => exact finite_acc_iff.mp (h n)

/-- The comparison statements need nesting and one-step strictness only on
certified descendants, not on arbitrary raw recursive expressions. -/
structure StageOrder (k : Nat) : Prop where
  accessible : Acc FiniteStep (tower k)
  nested : ∀ p, ReflTransGen FiniteStep p (tower k) → NestedAt FiniteStep p
  decreases : ∀ ⦃p c⦄, ReflTransGen FiniteStep p (tower k) → FiniteStep c p → ExprLt c p

theorem standard_lt_iff_path_of_stages (stages : ∀ n, StageOrder n) (x y : StandardExpr) :
    ExprLt x.val y.val ↔ TransGen FiniteStep x.val y.val := by
  obtain ⟨n, hx, hy⟩ := tower_common x.property y.property
  have s := stages n
  exact descendant_lt_iff_path s.accessible s.nested s.decreases ⟨_, hx⟩ ⟨_, hy⟩

theorem standard_isWellOrder_of_stages (stages : ∀ n, StageOrder n) :
    IsWellOrder StandardExpr (fun x y => ExprLt x.val y.val) where
  wf := by
    constructor
    intro y
    obtain ⟨n, hy⟩ := standard_iff_tower_path.mp y.property
    have ha := (descendant_accessible (stages n).accessible hy).transGen
    exact Subrelation.accessible (fun {x y} h => (standard_lt_iff_path_of_stages stages x y).mp h)
      (InvImage.accessible Subtype.val ha)
  trichotomous x y hxy hyx := by
    obtain ⟨n, hx, hy⟩ := tower_common x.property y.property
    have s := stages n
    have h := isWellOrder_descendant_comparison s.accessible s.nested s.decreases
    have e := h.trichotomous ⟨x.val,hx⟩ ⟨y.val,hy⟩ hxy hyx
    exact Subtype.ext (congrArg (fun z : Descendant FiniteStep (tower n) => z.val) e)

/-- A defined native API self-return on the empty word is excluded, and
the totality assertion can be checked independently of accessibility. -/
def TotalOnStandard : Prop := ∀ x, Standard x → ∀ n, ∃ y, fs x n = some y

theorem zeros_child {x : Expr} {n : Nat} (h : FiniteStep x (zeros n)) :
    ∃ k, n = k+1 ∧ x = zeros k := by
  cases n with
  | zero =>
    cases h with
    | finite _ _ _ hn _ => exact (hn rfl).elim
  | succ n =>
    cases h with
    | finite _ _ _ _ hs => exact ⟨_, rfl, (Option.some.inj hs).symm⟩

theorem zeros_edge (k : Nat) : FiniteStep (zeros k) (zeros (k+1)) :=
  .finite _ _ 0 (by simp [zeros]) rfl

theorem zeros_path {j k : Nat} (h : j ≤ k) : ReflTransGen FiniteStep (zeros j) (zeros k) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.tail (zeros_edge _)

private theorem zeros_columns (k : Nat) : (zeros k).columns = List.replicate k .nil := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeros, Expr.columns, ih, List.replicate_succ']

private theorem zeros_cmps (k : Nat) :
    (zeros k).comparators = List.replicate k (columnCmp .nil) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeros, Expr.comparators, ih, List.replicate_succ']; rfl

theorem cmp_zeros (i j : Nat) : cmp (zeros i) (zeros j) = compare i j := by
  simp only [cmp, zeros_columns, zeros_cmps]
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.replicate_succ, lexRun]
      change lexRun _ _ = compare (i+1) (j+1)
      rw [ih j]
      rcases Nat.lt_trichotomy i j with lt | rfl | gt
      · rw [Nat.compare_eq_lt.mpr lt, Nat.compare_eq_lt.mpr (Nat.succ_lt_succ lt)]
      · simp
      · rw [Nat.compare_eq_gt.mpr gt, Nat.compare_eq_gt.mpr (Nat.succ_lt_succ gt)]

theorem cmp_zeros_tower_one (k : Nat) : ExprLt (zeros k) (tower 1) := by
  change cmp (zeros k) (tower 1) = .lt
  rw [cmp, zeros_cmps]
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem tower_one_child {x : Expr} (h : FiniteStep x (tower 1)) :
    ∃ n, x = zeros (n+1) := by
  cases h with
  | finite _ _ n _ hs => exact ⟨n, Option.some.inj (hs.symm.trans (fs_tower_one n))⟩

private theorem lower_tower_one {x : Expr} (p : ReflTransGen FiniteStep x (tower 1)) :
    x = tower 1 ∨ ∃ n, x = zeros n := by
  have desc {y : Expr} (p : ReflTransGen FiniteStep x y) :
      (y = tower 1 ∨ ∃ n, y = zeros n) → (x = tower 1 ∨ ∃ n, x = zeros n) := by
    induction p with
    | refl => exact id
    | tail _ s ih =>
      rintro (rfl | ⟨n,rfl⟩)
      · obtain ⟨n,rfl⟩ := tower_one_child s
        exact ih (.inr ⟨_,rfl⟩)
      · obtain ⟨n,_,rfl⟩ := zeros_child s
        exact ih (.inr ⟨_,rfl⟩)
  exact desc p (.inl rfl)

theorem stageOrder_one : StageOrder 1 where
  accessible := finite_acc_iff.mpr acc_tower_one
  nested := by
    intro p hp x y hx hy
    rcases lower_tower_one hp with rfl | ⟨n,rfl⟩
    · obtain ⟨i,rfl⟩ := tower_one_child hx
      obtain ⟨j,rfl⟩ := tower_one_child hy
      rcases Nat.le_total (i+1) (j+1) with h | h
      · exact .inl (zeros_path h)
      · exact .inr (zeros_path h)
    · obtain ⟨i,rfl,rfl⟩ := zeros_child hx
      obtain ⟨j,h,rfl⟩ := zeros_child hy
      cases h
      exact .inl .refl
  decreases := by
    intro p c hp hc
    rcases lower_tower_one hp with rfl | ⟨n,rfl⟩
    · obtain ⟨_,rfl⟩ := tower_one_child hc
      exact cmp_zeros_tower_one _
    · obtain ⟨k,rfl,rfl⟩ := zeros_child hc
      exact (cmp_zeros k (k+1)).trans (Nat.compare_eq_lt.mpr (Nat.lt_succ_self _))

theorem StageOrder.restrict {i j : Nat} (s : StageOrder j) (h : i ≤ j) : StageOrder i where
  accessible := descendant_accessible s.accessible (tower_reachable h)
  nested p hp := s.nested p (hp.trans (tower_reachable h))
  decreases := fun {_ _} hp => s.decreases (hp.trans (tower_reachable h))

theorem stageOrder_zero : StageOrder 0 := stageOrder_one.restrict (by decide)

theorem tower_one_isWellOrder :
    IsWellOrder (Descendant FiniteStep (tower 1)) (fun x y => ExprLt x.val y.val) :=
  isWellOrder_descendant_comparison stageOrder_one.accessible stageOrder_one.nested
    stageOrder_one.decreases

end TBMS.Native
