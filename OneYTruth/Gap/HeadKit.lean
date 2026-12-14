import OneYTruth.Gap.RunTotal
import OneYTruth.Gap.BareAppend
import OneYTruth.Gap.KitInd
import OneYTruth.Gap.KitLaw
import OneYTruth.Gap.TestGraphs

/-! The arithmetic structure determined by a head. Program tests, including
their values on nonstandard arguments, are defined in its pure language. -/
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

open KitEval

def testFormula (c : Code) : Binary where
  form w x y :=
    let z := w+x+y+1
    let v := z+1
    bounded z w (bounded v w (.and (Index.zero z)
      (.and (Check.succOf z v) (call (program c) w x y v))))
  eval V w x y := ∃ z, Mem V z w ∧ ∃ v, Mem V v w ∧ Index.Zero V z ∧
    Check.Succ V z v ∧ Call (program c) V w x y v
  small _ _ _ := .bd _ _ (by omega) (.bd _ _ (by omega)
    (.both (Val.empty_matrix _) (.both (Pure.succ_matrix _ _) (call_small _ _ _ _ _))))
  slots w x y i h := by
    have := NatPlus.zero_slots (w+x+y+1) i
    have := Pure.succ_slots (w+x+y+1) (w+x+y+1+1) i
    have := call_slots (program c) w x y (w+x+y+1+1) i
    simp only [bounded,bel,free,forall_const] at h
    grind only
  read _ _ _ := by
    simp (disch := omega) only [bounded,Real,bel,Mem,Index.zero_real,Check.succ_real,
      call_read,update_self,update_of_ne]

def formula (t : ℕ) := testFormula (Denumerable.ofNat Code t)

theorem lookup_total : NoSearch Raw.lookupCode := by
  exact ⟨trivial,BareAppend.primitive⟩

noncomputable def kit : Kit (Num V) where
  zero := N.zero
  S := N.S
  left := P.left
  right := P.right
  pair := P.pair
  run := run H
  lookup x := (total P Raw.lookupCode lookup_total x).choose

theorem correct (t : ℕ) (x y : Num V) :
    (formula t).eval (part V) ω₀ (ι x) (ι y) ↔ tests (kit P) t x y := by
  simp only [formula,testFormula,exists_num,N.zero_spec,two_eq,N.succ_spec,
    exists_eq_left,call_iff P]
  rfl

theorem lookup (x y : Num V) :
    (kit P).run Raw.lookupCode x y ↔ y = (kit P).lookup x := by
  have e : run H Raw.lookupCode x ((kit P).lookup x) :=
    (total P _ lookup_total x).choose_spec
  exact ⟨fun d => functional P Raw.lookupCode x _ _ d e,fun h => h.symm ▸ e⟩

theorem equations : Equations (kit P) :=
  ⟨P.left_pair,P.right_pair,P.pair_unpair,functional P,total P,zero_eq N,succ_eq N,
    left_eq P,right_eq P,pair_eq P,comp_eq,prec_zero P,prec_succ P⟩

def ltNum (V : ℕ → U → U → Prop) (i j : Num V) := Mem V i.val j.val

theorem discrete : Discrete (kit P) (ltNum V) := by
  letI := numOrder H
  exact ⟨inferInstanceAs (IsStrictTotalOrder (Num V) (· < ·)),N.zero_min,N.cut,N.pred⟩

theorem induced : Induction (kit P) (ltNum V) :=
  KitInd.induction H N (kit P) rfl rfl (call_iff P)

theorem coding : Coding (kit P) (ltNum V) := by
  refine ⟨P.left_le,P.right_le,?_,lookup P,rfind_eq P⟩
  let q := equations P
  let f := BareAppend.rest q
  let d : PairGraph.Defines H f := defines P BareAppend.skip f fun x y z =>
    ⟨fun h => q.functional BareAppend.skip (P.pair x y) _ _ h (BareAppend.rest_spec q x y),
     fun e => e.symm ▸ BareAppend.rest_spec q x y⟩
  let g := defines P Raw.lookupCode (BareAppend.digit (kit P)) (fun _ _ => lookup P _)
  exact BareAppend.append q (discrete P) (lookup P)
    (BareAppend.induction H N (kit P) q rfl rfl d g)

noncomputable def structureOf := KitEval.raw (equations P) (discrete P) (induced P) (coding P)

theorem order : tests (kit P) lessIndex = ltNum V :=
  (equations P).lessIndex_eq (discrete P) (induced P)

theorem pairLaw : PA.PairLaw (structureOf P) (PA.numbers _) :=
  KitLaw.law P _ rfl rfl rfl rfl (order P)

theorem laws (D : (Num V → Prop) → Prop) :
    ∀ p ∈ paBase, Valid (tests (kit P)) D p :=
  KitEval.pa (equations P) (discrete P) (induced P) (coding P) (pairLaw P) D

/-- Satisfaction of the definitions of the extra predicate symbols. -/
structure Named (H : HeadData V) : Prop where
  dom : ∀ t x y, V (2*t+2) x y → NatObj V x ∧ NatObj V y
  ok : ∀ t (x y : Num V), (formula t).eval (part V) (wObj H)
      (OldInduction.old H x) (OldInduction.old H y) ↔ Tests V t x y

noncomputable def canonical (H : HeadData V) :=
  let n := BareNumbers.numbers H
  BarePair.pairing H n (BareNumbers.arithmetic H n)

theorem tests_eq (g : Named H) : Tests V = tests (kit P) :=
  funext fun t => funext fun x => funext fun y =>
    propext (((g.ok t x y).symm).trans (correct P t x y))

theorem Named.frame (g : Named H) : Frame V (fun _ => True) := by
  obtain ⟨G⟩ := TestGraphs.graphs H formula g.dom g.ok
  let C := canonical H
  apply G.frame
  · rw [tests_eq C g,order]
    exact fun _ _ => Iff.rfl
  · rw [tests_eq C g]
    exact laws C _

theorem model_raw {W : ℕ → Num V → Num V → Prop} (e : W = tests (kit P)) :
    ∃ A : Raw W, (letI := numOrder H; KeyDecode.Numbers A) ∧
      PA.PairLaw A (PA.numbers A) ∧ A.pair = P.pair ∧ A.run = run H := by
  subst W
  letI := numOrder H
  refine ⟨structureOf P,?_,pairLaw P,rfl,rfl⟩
  constructor
  · rw [order]
    exact fun _ _ => Iff.rfl
  · rw [order]
    exact N.zero_min
  · rw [order]
    exact N.cut
  · exact N.pred

theorem Named.arithmetic (g : Named H) :
    ∃ A : Raw (Tests V), (letI := numOrder H; KeyDecode.Numbers A) ∧
      PA.PairLaw A (PA.numbers A) ∧ NatPlus.Mixed H A ∧ A.run = run H := by
  let C := canonical H
  obtain ⟨A,h,l,p,r⟩ := model_raw C (tests_eq C g)
  have pr := PairGraph.projections H g.frame A l
    (KitLaw.addDef C A p r) (KitLaw.mulDef C A p r)
  exact ⟨A,h,l,(HeadTest.mixed_iff H g.frame h l).mpr pr,r⟩

#print axioms equations
#print axioms coding
#print axioms laws
#print axioms Named.frame
#print axioms Named.arithmetic

end OmegaY.PTO.Gap.Thin.BareRun
