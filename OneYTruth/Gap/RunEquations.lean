import OneYTruth.Gap.BareRun
import OneYTruth.Gap.BarePair

/-! Evaluation equations on all internal natural numbers. -/
namespace OmegaY.PTO.Gap.Thin.BareRun
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Nat.Partrec (Code)
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

open BareNumbers (Naturals Arithmetic)
open BarePair (Pairing)
open OldInduction (old)
open NatPlus (wObj)
open Calibration (NoSearch)
variable {H : HeadData V} {N : Naturals H} {B : Arithmetic H N} (P : Pairing H N B)
local notation "ι" => OldInduction.old H
local notation "ω₀" => wObj H


theorem exists_num {Q : Old V → Prop} :
    (∃ x, Mem (part V) x ω₀ ∧ Q x) ↔ ∃ i : Num V, Q (ι i) := by
  constructor
  · rintro ⟨x,m,q⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H _ m
    exact ⟨i,q⟩
  · rintro ⟨i,q⟩
    exact ⟨_,NatPlus.mem H i,q⟩

theorem add_iff (B : Arithmetic H N) (x y z : Num V) :
    NatPlus.Cert (part V) (NatPlus.Plus (part V)) ω₀ (ι x) (ι y) (ι z) ↔
      B.plus x y = z := B.plus_spec x y z

theorem mul_iff (B : Arithmetic H N) (x y z : Num V) :
    NatPlus.Cert (part V) (NatPlus.Times (part V) ω₀) ω₀ (ι x) (ι y) (ι z) ↔
      B.times x y = z := B.times_spec x y z

theorem paired_iff (x y z : Num V) :
    Paired (part V) ω₀ (ι x) (ι y) (ι z) ↔ P.pair x y = z := by
  simp only [Paired,exists_num,add_iff B,mul_iff B,exists_eq_left']
  change (∃ m, (Mem V x.val y.val ∧ B.times y y = m ∧ B.plus m x = z) ∨
    (¬Mem V x.val y.val ∧ B.times x x = m ∧ B.plus (B.plus m x) y = z)) ↔ _
  by_cases h : Mem V x.val y.val
  · simp only [h,not_true_eq_false,false_and,or_false,true_and,exists_eq_left',(P.law x y).1 h]
  · simp only [h,not_false_eq_true,false_and,false_or,true_and,exists_eq_left',(P.law x y).2 h]

def run (H : HeadData V) (c : Code) (x y : Num V) :=
  (program c).eval (part V) (wObj H) (OldInduction.old H x) (OldInduction.old H y)

theorem call_iff (c : Code) (x y z : Num V) :
    Call (program c) (part V) ω₀ (ι x) (ι y) (ι z) ↔ run H c (P.pair x y) z := by
  simp only [Call,exists_num,paired_iff P,exists_eq_left',run]

def defines (c : Code) (f : Num V → Num V → Num V)
    (spec : ∀ a b z, run H c (P.pair a b) z ↔ z = f a b) : PairGraph.Defines H f where
  form := call (program c)
  small := call_small _
  slots := call_slots _
  spec w x y z σ i j k hw hx hy hz := by
    rw [call_read,show σ w = ω₀ from Subtype.ext hw,show σ x = ι i from Subtype.ext hx,
        show σ y = ι j from Subtype.ext hy,show σ z = ι k from Subtype.ext hz,call_iff P,spec,eq_comm]

theorem zero_eq (N : Naturals H) (x y : Num V) : run H .zero x y ↔ y = N.zero :=
  N.zero_spec _

theorem succ_eq (N : Naturals H) (x y : Num V) : run H .succ x y ↔ y = N.S x :=
  N.succ_spec _ _

theorem left_eq (x y : Num V) : run H .left x y ↔ y = P.left x := by
  simp only [run,program,left,exists_num,paired_iff P]
  constructor
  · rintro ⟨v,rfl⟩
    exact (P.left_pair _ _).symm
  · rintro rfl
    exact ⟨_,P.pair_unpair _⟩

theorem right_eq (x y : Num V) : run H .right x y ↔ y = P.right x := by
  simp only [run,program,right,exists_num,paired_iff P]
  constructor
  · rintro ⟨v,rfl⟩
    exact (P.right_pair _ _).symm
  · rintro rfl
    exact ⟨_,P.pair_unpair _⟩

theorem pair_eq (c d : Code) (x y : Num V) :
    run H (.pair c d) x y ↔ ∃ u v, run H c x u ∧ run H d x v ∧ y = P.pair u v := by
  simp only [run,program,combine,exists_num,paired_iff P,eq_comm]

theorem comp_eq (c d : Code) (x y : Num V) :
    run H (.comp c d) x y ↔ ∃ u, run H d x u ∧ run H c u y := by
  simp only [run,program,comp,exists_num]

theorem pair_inj {x y a b : Num V} :
    P.pair x y = P.pair a b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    exact ⟨by simpa only [P.left_pair] using congrArg P.left h,
      by simpa only [P.right_pair] using congrArg P.right h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem two_eq {α : Type} {x : α} {p : α → α → Prop} :
    (∃ u v, u = x ∧ p u v) ↔ ∃ v, p x v := by
  constructor
  · rintro ⟨_,v,rfl,h⟩; exact ⟨v,h⟩
  · rintro ⟨v,h⟩; exact ⟨_,v,rfl,h⟩

theorem prec_eq (c d : Code) (a i y : Num V) :
    run H (.prec c d) (P.pair a i) y ↔
      Indexed.Computed H (ops (program c) (program d) (part V) ω₀) a i y := by
  simp only [run,program,recurse,exists_num,paired_iff P,pair_inj P,and_assoc,two_eq,
    exists_eq_left,Indexed.Computed]

theorem prec_zero (c d : Code) (a y : Num V) :
    run H (.prec c d) (P.pair a N.zero) y ↔ run H c a y := by
  rw [prec_eq P,Indexed.computed_zero H N]
  rfl

theorem prec_succ (c d : Code) (a i y : Num V) :
    run H (.prec c d) (P.pair a (N.S i)) y ↔
      ∃ u, run H (.prec c d) (P.pair a i) u ∧ run H d (P.pair a (P.pair i u)) y := by
  simp only [prec_eq P,Indexed.computed_step H N]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  simp only [ops,exists_num,paired_iff P,run]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact h
  · intro h; exact ⟨_,_,rfl,rfl,h⟩

theorem rfind_eq (c : Code) (a m y : Num V) :
    run H (.rfind' c) (P.pair a m) y ↔ ¬Mem V y.val m.val ∧
      run H c (P.pair a y) N.zero ∧
      ∀ t : Num V, ¬Mem V t.val m.val → Mem V t.val y.val →
        ∃ v, run H c (P.pair a t) v ∧ v ≠ N.zero := by
  unfold run
  rw [program]
  simp only [search,exists_num,paired_iff P,pair_inj P,and_assoc,two_eq,exists_eq_left,
    N.zero_spec,call_iff P,ne_eq,(OldInduction.old_inj H).eq_iff]
  simp only [not_exists,not_and,not_not]
  simp only [Classical.not_imp,not_forall]
  rfl

#print axioms prec_succ
#print axioms rfind_eq

end OmegaY.PTO.Gap.Thin.BareRun
