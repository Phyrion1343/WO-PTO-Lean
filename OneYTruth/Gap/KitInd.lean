import OneYTruth.Gap.BareRun
import OneYTruth.Gap.BarePair
import OneYTruth.Gap.KitEval

/-!
# Induction for comparison programs in the head

Each induction used to evaluate subtraction comes from separation for
a pure formula of the head. The formulas quantify over all members of
the named number object, with a free parameter for the minuend.
-/
namespace OmegaY.PTO.Gap.Thin.KitInd
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open Nat.Partrec (Code)
open KitEval BareRun

variable {U : Type} {V : ℕ → U → U → Prop}
    (H : HeadData V) (N : BareNumbers.Naturals H)
    (K : Kit (Num V)) (z : K.zero = N.zero) (s : K.S = N.S)
    (calliff : ∀ c x y t, Call (program c) (part V) (NatPlus.wObj H)
        (OldInduction.old H x) (OldInduction.old H y) (OldInduction.old H t) ↔ K.run c (K.pair x y) t)

def args (a b : Num V) : ℕ → Old V :=
  update (update (fun _ => NatPlus.wObj H) 2 (OldInduction.old H a)) 3 (OldInduction.old H b)

def allNums (p : Formula) : Formula := (bounded 4 1 p.neg).neg

theorem all_small {p : Formula} (m : Matrix false p) : Matrix false (allNums p) :=
  .neg (.bd _ _ (by decide) (.neg m))

theorem all_real (p : Formula) (σ : ℕ → Old V) (e : (σ 1).val = H.omega) :
    (allNums p).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
    ∀ y : Num V, p.Real (part V) (fun _ => True) (update σ 4 (OldInduction.old H y))
      (fun _ _ => False) := by
  rw [allNums,Real,PairGraph.bounded_num H _ _ _ (by decide) _ e]
  simp only [Real,not_exists,not_not]
  rfl

def sub (x i y : ℕ) := call (program subtract) 1 x i y

theorem sub_small (x i y : ℕ) : Matrix false (sub x i y) := call_small _ _ _ _ _

def shiftFormula : Formula := bounded 5 1
    (.and (Check.succOf 0 5) (allNums (iffF (sub 3 5 4) (sub 2 0 4))))

theorem shift_small : Matrix false shiftFormula :=
  .bd _ _ (by decide) (.both (Pure.succ_matrix _ _)
    (all_small (Val.iff_matrix (sub_small _ _ _) (sub_small _ _ _))))

def positiveFormula : Formula := allNums (iffF (.neg (sub 4 0 2)) (bel 0 4))

theorem positive_small : Matrix false positiveFormula :=
  all_small (Val.iff_matrix (.neg (sub_small _ _ _)) (.mem _ _))

include calliff in
theorem zero_real (i : Num V) :
    (sub 2 0 2).Real (part V) (fun _ => True)
      (update (args H K.zero K.zero) 0 (OldInduction.old H i)) (fun _ _ => False) ↔
      subOf K K.zero i K.zero := by
  simp (disch := decide) only [sub,call_read,args,update_of_ne,update_self]
  exact calliff _ _ _ _

include s calliff in
theorem shift_real (x i : Num V) :
    shiftFormula.Real (part V) (fun _ => True)
      (update (args H x (K.S x)) 0 (OldInduction.old H i)) (fun _ _ => False) ↔
      ∀ y, subOf K (K.S x) (K.S i) y ↔ subOf K x i y := by
  rw [shiftFormula,PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [args,NatPlus.wObj])]
  have eq (j : Num V) : Check.Succ (part V) (OldInduction.old H i) (PairGraph.oldNum H j) ↔ j = K.S i := by
    rw [s]
    exact N.succ_spec i j
  have iff : (∃ j, j = K.S i ∧ ∀ y, subOf K (K.S x) j y ↔ subOf K x i y) ↔
      ∀ y, subOf K (K.S x) (K.S i) y ↔ subOf K x i y := by simp
  refine Iff.trans ?_ iff
  refine exists_congr fun j => ?_
  rw [Real,Check.succ_real,all_real H _ _ (by simp [args,NatPlus.wObj])]
  refine and_congr ?_ (forall_congr' fun y => ?_)
  · simpa (disch := decide) only [update_of_ne,update_self] using eq j
  simp (disch := decide) only [real_iffF,sub,call_read,args,update_of_ne,update_self]
  exact iff_congr (calliff _ _ _ _) (calliff _ _ _ _)

include calliff in
theorem positive_real (i : Num V) :
    positiveFormula.Real (part V) (fun _ => True)
      (update (args H K.zero K.zero) 0 (OldInduction.old H i)) (fun _ _ => False) ↔
      ∀ j : Num V, ¬subOf K j i K.zero ↔ Mem V i.val j.val := by
  rw [positiveFormula,all_real H _ _ (by simp [args,NatPlus.wObj])]
  refine forall_congr' fun j => ?_
  simp (disch := decide) only [real_iffF,sub,Real,call_read,args,update_of_ne,update_self]
  exact iff_congr (not_congr (calliff _ _ _ _)) Iff.rfl

include z s in
theorem lift {p : Formula} {σ : ℕ → Old V} {P : Num V → Prop} (m : Matrix false p)
    (spec : ∀ i, p.Real (part V) (fun _ => True)
      (update σ 0 (OldInduction.old H i)) (fun _ _ => False) ↔ P i) :
    Induced K P := by
  unfold Induced
  rw [z,s]
  exact BareNumbers.induction H N p m σ P spec

include z s calliff in
theorem induction : KitEval.Induction K (fun x y => Mem V x.val y.val) := by
  exact ⟨lift H N K z s (sub_small _ _ _) (zero_real H K calliff),
    fun x => lift H N K z s shift_small (shift_real H N K s calliff x),
    lift H N K z s positive_small (positive_real H K calliff)⟩

#print axioms induction
end OmegaY.PTO.Gap.Thin.KitInd
