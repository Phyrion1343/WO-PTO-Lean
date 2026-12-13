import TBMS.Stages
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank

/-! Ranks of accessible native expressions. The countability proof uses the
actual natural-number branching of FS. Ordinal sums below use ordinary
ordinal addition in physical left-to-right order. -/
namespace TBMS.Native

open Relation
open scoped Ordinal

theorem finiteStep_iff_fs {x y : Expr} :
    FiniteStep y x ↔ x ≠ .nil ∧ ∃ n, fs x n = some y := by
  constructor
  · intro h
    cases h with
    | finite _ _ n hn hy => exact ⟨hn,n,hy⟩
  · rintro ⟨h,n,hy⟩
    exact .finite _ _ n h hy

private theorem countable_children (x : Expr) : Countable {y // FiniteStep y x} := by
  classical
  let pick (y : {y // FiniteStep y x}) := ((finiteStep_iff_fs.mp y.property).2).choose
  have spec (y : {y // FiniteStep y x}) : fs x (pick y) = some y.val :=
    ((finiteStep_iff_fs.mp y.property).2).choose_spec
  apply Function.Injective.countable (f := pick)
  intro y z hz
  exact Subtype.ext (Option.some.inj ((spec y).symm.trans (hz ▸ spec z)))

theorem rank_lt_omega_one {x : Expr} (h : Acc FiniteStep x) : h.rank < ω₁ := by
  induction h with
  | intro x below ih =>
    rw [Acc.rank_eq]
    haveI := countable_children x
    exact Ordinal.iSup_lt_omega_one fun y => (Cardinal.isSuccLimit_omega 1).succ_lt (ih _ y.property)

theorem rank_lt_of_path {x y : Expr} (hy : Acc FiniteStep y) (h : TransGen FiniteStep x y) :
    (hy.inv_of_transGen h).rank < hy.rank := by
  induction h with
  | single step => exact hy.rank_lt_of_rel step
  | tail _ step ih => exact (ih (hy.inv step)).trans (hy.rank_lt_of_rel step)

theorem rank_nil (h : Acc FiniteStep .nil) : h.rank = 0 := by
  haveI : IsEmpty {y // FiniteStep y .nil} := ⟨fun y => (finiteStep_iff_fs.mp y.property).1 rfl⟩
  simp [h.rank_eq]

/-- Recurrence with the indices of the original FS. Coincident indexed
children have no multiplicity in the ordinal supremum. -/
theorem rank_indexed {x : Expr} (h : Acc FiniteStep x) (nonempty : x ≠ .nil)
    (child : Nat → Expr) (allFS : ∀ n, fs x n = some (child n)) :
    h.rank = ⨆ n, Order.succ (h.inv (Step.finite x (child n) n nonempty (allFS n) :
      FiniteStep (child n) x)).rank := by
  apply le_antisymm
  · rw [h.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨y,hy⟩
    obtain ⟨_,n,hn⟩ := finiteStep_iff_fs.mp hy
    obtain rfl : y = child n := Option.some.inj (hn.symm.trans (allFS n))
    apply Ordinal.le_iSup (i := n)
  · exact Ordinal.iSup_le fun n => Order.succ_le_of_lt (h.rank_lt_of_rel
      (Step.finite x (child n) n nonempty (allFS n) : FiniteStep (child n) x))

theorem rank_one (h : Acc FiniteStep one) : h.rank = 1 := by
  rw [rank_indexed h (by decide) (fun _ => .nil) (fun _ => rfl)]
  simp [rank_nil]

/-- Rank agreement on the standard domain of one accessible root, using the
actual nested-child and strict comparison properties of that root. -/
theorem rank_lt_iff_comparison {r : Expr} (hr : Acc FiniteStep r)
    (nested : ∀ p, ReflTransGen FiniteStep p r → TBMS.NestedAt FiniteStep p)
    (decreases : ∀ ⦃p c⦄, ReflTransGen FiniteStep p r → FiniteStep c p → ExprLt c p)
    {x y : Expr} (hx : ReflTransGen FiniteStep x r) (hy : ReflTransGen FiniteStep y r) :
    (TBMS.descendant_accessible hr hx).rank < (TBMS.descendant_accessible hr hy).rank ↔ ExprLt x y := by
  rw [TBMS.descendant_lt_iff_path hr nested decreases ⟨x,hx⟩ ⟨y,hy⟩]
  refine ⟨fun h => ?_,fun h => rank_lt_of_path (TBMS.descendant_accessible hr hy) h⟩
  rcases TBMS.comparable_of_common_root hr nested hx hy with hxy | hyx
  · rcases reflTransGen_iff_eq_or_transGen.mp hxy with rfl | hxy
    · exact False.elim (lt_irrefl _ h)
    · exact hxy
  · rcases reflTransGen_iff_eq_or_transGen.mp hyx with rfl | hyx
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (h.asymm (rank_lt_of_path (TBMS.descendant_accessible hr hx) hyx))

/-- An isolated suffix, with a fixed physical prefix. Direct FS equalities
are sufficient: no assumptions about the ranks of composite words occur. -/
structure IsolatedSuffix (join : Expr → Expr) (admitted : Expr → Prop) : Prop where
  nonempty : ∀ v, admitted v → v ≠ .nil → join v ≠ .nil
  total : ∀ v, admitted v → v ≠ .nil → ∀ n, ∃ w, fs v n = some w
  closed : ∀ v, admitted v → v ≠ .nil → ∀ n w, fs v n = some w → admitted w
  expand : ∀ v, admitted v → v ≠ .nil → ∀ n, fs (join v) n = (fs v n).map join

theorem rank_isolated_suffix {join : Expr → Expr} {admitted : Expr → Prop}
    (iso : IsolatedSuffix join admitted) (base : Acc FiniteStep (join .nil))
    {v : Expr} (hv : Acc FiniteStep v) (hadm : admitted v) :
    ∃ h : Acc FiniteStep (join v), h.rank = base.rank + hv.rank := by
  classical
  induction hv with
  | intro v acc ih =>
    let hv : Acc FiniteStep v := Acc.intro v acc
    by_cases empty : v = .nil
    · subst v
      exact ⟨base,by rw [rank_nil,add_zero]⟩
    choose next hNext using iso.total v hadm empty
    have hStep (n : Nat) : FiniteStep (next n) v := .finite _ _ n empty (hNext n)
    have hJoined (n : Nat) : fs (join v) n = some (join (next n)) := by
      rw [iso.expand v hadm empty n,hNext n]
      rfl
    have hChild (n : Nat) := ih (next n) (hStep n) (iso.closed v hadm empty n _ (hNext n))
    have live := iso.nonempty v hadm empty
    have accessible : Acc FiniteStep (join v) := by
      constructor
      intro y hy
      obtain ⟨_,n,hn⟩ := finiteStep_iff_fs.mp hy
      obtain rfl : y = join (next n) := Option.some.inj (hn.symm.trans (hJoined n))
      exact (hChild n).choose
    refine ⟨accessible,?_⟩
    rw [rank_indexed accessible live (fun n => join (next n)) hJoined,
      rank_indexed hv empty next hNext,Ordinal.add_iSup]
    apply iSup_congr
    intro n
    have h := (hChild n).choose_spec
    change Order.succ (hChild n).choose.rank = base.rank + Order.succ (acc _ (hStep n)).rank
    rw [h]
    simp [Order.succ_eq_add_one,add_assoc]

/-- In a nonsplitting branch each indexed child is single-zero. Strict
nesting of children allows the successor in the rank recurrence to be removed. -/
theorem principal_rank_of_nested_children {x : Expr} (h : Acc FiniteStep x)
    (live : x ≠ .nil) (child : Nat → Expr) (hfs : ∀ n, fs x n = some (child n))
    (nested : ∀ n, TransGen FiniteStep (child n) (child (n+1)))
    (principal : ∀ n, Ordinal.IsPrincipal (· + ·)
      (h.inv (Step.finite _ _ n live (hfs n) : FiniteStep (child n) x)).rank) :
    Ordinal.IsPrincipal (· + ·) h.rank := by
  let ρ (n : Nat) := (h.inv (Step.finite _ _ n live (hfs n) : FiniteStep (child n) x)).rank
  have strict : StrictMono ρ := strictMono_nat_of_lt_succ fun n =>
    rank_lt_of_path (h.inv (Step.finite _ _ (n+1) live (hfs (n+1)) : FiniteStep (child (n+1)) x))
      (nested n)
  rw [rank_indexed h live child hfs]
  change Ordinal.IsPrincipal (· + ·) (⨆ n, Order.succ (ρ n))
  simp only [Order.succ_eq_add_one,Ordinal.iSup_add_one strict]
  exact Ordinal.IsPrincipal.iSup principal

/-- In the splitting branch the child consists of n+1 copies of a nonempty
component with rank d. The supremum of the original child ranks is d * ω. -/
theorem rank_of_repeated_children {x : Expr} (h : Acc FiniteStep x)
    (live : x ≠ .nil) (child : Nat → Expr) (hfs : ∀ n, fs x n = some (child n))
    (d : Ordinal) (positive : 0 < d) (repeated : ∀ n,
      (h.inv (Step.finite _ _ n live (hfs n) : FiniteStep (child n) x)).rank = d * (n+1 : Nat)) :
    h.rank = d * ω := by
  let r (n : Nat) : Ordinal := d * (n+1 : Nat)
  have strict : StrictMono r := fun i j h =>
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.succ_lt_succ h)) positive
  rw [rank_indexed h live child hfs]
  simp_rw [repeated,Order.succ_eq_add_one]
  change (⨆ n, r n + 1) = _
  rw [Ordinal.iSup_add_one strict,← Ordinal.iSup_mul_natCast]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun k : Nat => d * k) (n+1)
  · apply Ordinal.iSup_le
    intro n
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ n)) positive.le).trans
      (Ordinal.le_iSup r n)

theorem principal_mul_omega (d : Ordinal) : Ordinal.IsPrincipal (· + ·) (d * ω) :=
  Ordinal.isPrincipal_add_mul_of_isPrincipal_add _ Ordinal.one_lt_omega0.ne' Ordinal.isPrincipal_add_omega0


/-- Physical repetitions are accumulated from the left, so the ordinal
formula is right multiplication by the number of repeated components. -/
def componentCopies (join : Expr → Expr → Expr) (d : Expr) : Nat → Expr
  | 0 => .nil
  | n + 1 => join (componentCopies join d n) d

theorem rank_componentCopies {join : Expr → Expr → Expr} (unit : ∀ p, join p .nil = p)
    {d : Expr} (hd : Acc FiniteStep d) {adm : Expr → Prop} (hadm : adm d)
    (iso : ∀ n, IsolatedSuffix (join (componentCopies join d n)) adm) (n : Nat) :
    ∃ h : Acc FiniteStep (componentCopies join d n), h.rank = hd.rank * n := by
  induction n with
  | zero =>
    exact ⟨finite_acc_iff.mpr (acc_zeros 0),by simp [componentCopies,rank_nil]⟩
  | succ n ih =>
    obtain ⟨old,hr⟩ := ih
    let p := componentCopies join d n
    have base : Acc FiniteStep (join p .nil) := (unit p).symm ▸ old
    have baseRank : base.rank = old.rank := by
      generalize hq : join p .nil = q at base
      obtain rfl : q = p := hq.symm.trans (unit p)
      rfl
    obtain ⟨next,hnext⟩ := rank_isolated_suffix (iso n) base hd hadm
    refine ⟨next,?_⟩
    exact hnext.trans (by rw [baseRank,hr,Nat.cast_succ,mul_add,mul_one])

/-- Syntactic input for single-zero induction. Splitting requires the actual
children to be physical repetitions; nonsplitting requires real paths between
consecutive native children. No rank assumption is part of either case. -/
inductive ComponentChildren (join : Expr → Expr → Expr) (single : Expr → Prop)
    (x : Expr) : Prop where
  | nested (child : Nat → Expr) (hfs : ∀ n, fs x n = some (child n))
      (closed : ∀ n, single (child n))
      (paths : ∀ n, TransGen FiniteStep (child n) (child (n+1)))
  | copies (d : Expr) (hd : single d) (adm : Expr → Prop) (hadm : adm d)
      (hfs : ∀ n, fs x n = some (componentCopies join d (n+1)))
      (iso : ∀ n, IsolatedSuffix (join (componentCopies join d n)) adm)

theorem rank_principal_of_componentChildren {join : Expr → Expr → Expr}
    (emptyLeft : ∀ d, join .nil d = d) (emptyRight : ∀ d, join d .nil = d)
    (single : Expr → Prop) (live : ∀ d, single d → d ≠ .nil)
    (classify : ∀ d, single d → d ≠ one → ComponentChildren join single d)
    {x : Expr} (h : Acc FiniteStep x) (hx : single x) :
    Ordinal.IsPrincipal (· + ·) h.rank := by
  induction h with
  | intro x below ih =>
    let ha : Acc FiniteStep x := Acc.intro x below
    by_cases he : x = one
    · subst x
      rw [rank_one]
      exact Ordinal.isPrincipal_add_one
    cases classify x hx he with
    | nested child hfs closed paths =>
      exact principal_rank_of_nested_children ha (live x hx) child hfs paths
        (fun n => ih _ (Step.finite x _ n (live x hx) (hfs n)) (closed n))
    | copies d hd adm hadm hfs iso =>
      have h0 : fs x 0 = some d := by simpa [componentCopies,emptyLeft] using hfs 0
      have da : Acc FiniteStep d := below _ (.finite _ _ 0 (live x hx) h0)
      obtain ⟨z,hz⟩ := (iso 0).total d hadm (live _ hd) 0
      have pos : 0 < da.rank := bot_le.trans_lt (da.rank_lt_of_rel
        (Step.finite _ _ 0 (live _ hd) hz : FiniteStep z d))
      have eqr := rank_of_repeated_children ha (live x hx) _ hfs da.rank pos (fun n =>
        (rank_componentCopies emptyRight da hadm iso (n+1)).choose_spec)
      rw [eqr]
      exact principal_mul_omega _

end TBMS.Native

