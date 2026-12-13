import TBMS.PTO.FairPR
import TBMS.PTO.FairWitness
import OneYTruth.PairPTO.Presentation

namespace TBMS.PTO.Fair.Code
open OneY.PairPTO Calibration
open scoped Classical
noncomputable section
variable {L : Nat → Nat → Prop} {A : Type} [Primcodable A] (hL : PrimrecRel L)

def advance (L : Nat → Nat → Prop) (t : Nat) (D : Data) : Data :=
  let a := Source.schedule t
  execute L D a.k a.c a.u

include hL

theorem pr_execute {D : A → Data} {q x y : A → Nat}
    (h : Primrec D) (j : Primrec q) (a : Primrec x) (b : Primrec y) :
    Primrec fun z => execute L (D z) (q z) (x z) (y z) := by
  exact Primrec.ite (pr_enabled h j a b) (pr_apply hL h j a b)
    (pr_apply hL h (Primrec.const 0) (Primrec.const 0) (Primrec.const 1))

theorem pr_advance : Primrec₂ (advance L) := by
  have a := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Nat × Data => z.1) from Primrec.fst)
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have z := pr_execute (A:=Nat × Data) hL Primrec.snd (Primrec.fst.comp a)
    (Primrec.fst.comp c) (Primrec.snd.comp c)
  exact Primrec₂.mk z

theorem pr_stage : Primrec (fun m => data (atTime L m)) := by
  refine (Primrec.nat_rec₁ (data (start L)) (pr_advance hL)).of_eq ?_
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change advance L m (Nat.rec (motive:=fun _ => Data)
      (data (start L)) (advance L) m) = _
    rw [ih]
    exact execute_eq (run L m) (Source.schedule m)

theorem pr_held {m i x y : A → Nat}
    (hm : Primrec m) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => (atTime L (m a)).Held (i a) (x a) (y a)) :=
  (pr_enabled ((pr_stage hL).comp hm) hi hx hy).of_eq (fun _ => enabled_data)

theorem primrec : PrimrecRel (Lt L) := by
  have m : Primrec (fun z : Nat × Nat => max z.1 z.2) := Primrec.nat_max
  have h := (pr_stage hL).comp m
  have p := Primrec.nat_lt.comp (pr_pos.comp h Primrec.fst) (pr_pos.comp h Primrec.snd)
  apply PrimrecPred.of_eq p
  rintro ⟨x,y⟩
  have a := born L (max x y)
  rw [pos_data (lt_of_le_of_lt (le_max_left x y) a),
      pos_data (lt_of_le_of_lt (le_max_right x y) a)]
  exact (lt_iff _ _ _).symm

omit hL in
theorem atoms_re (h : PrimrecRel L) :
    REPred (fun a : Nat × Nat => Edge L a.1 a.2.unpair.1 a.2.unpair.2) := by
  have b : Primrec (fun z : (Nat × Nat) × Nat => z.1.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
  let seen (z : Nat × Nat) (m : Nat) := (atTime L m).Held z.1 z.2.unpair.1 z.2.unpair.2
  have check : PrimrecPred (fun z : (Nat × Nat) × Nat => seen z.1 z.2) :=
    pr_held h Primrec.snd (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp b) (Primrec.snd.comp b)
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (seen z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro ok
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp ok
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

theorem realized : ∃ W : Static L (Lt L),
    REPred (fun a : Nat × Nat => W.edge a.1 a.2.unpair.1 a.2.unpair.2) :=
  ⟨witness L,atoms_re hL⟩

variable [IsWellOrder Nat (Lt L)]
def presentation (L : Nat → Nat → Prop) [IsWellOrder Nat (Lt L)] (h : PrimrecRel L) : Presentation :=
  Presentation.family (fun _ => Lt L) ((primrec h).comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ => inferInstanceAs (IsWellOrder Nat (Lt L))) 0

theorem lt : (presentation L hL).lt = Lt L := rfl

theorem primitive : NoSearch (presentation L hL).index :=
  Presentation.family_noSearch _ _ _ _

theorem otp : (presentation L hL).otp = Ordinal.type (Lt L) := rfl

end
end TBMS.PTO.Fair.Code
#print axioms TBMS.PTO.Fair.Code.primrec
#print axioms TBMS.PTO.Fair.Code.realized
#print axioms TBMS.PTO.Fair.Code.primitive
