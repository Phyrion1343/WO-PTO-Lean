import OneYTruth.OmegaPTO.FairPR
import OneYTruth.OmegaPTO.FairExact

/-! The comparator stops by max x y. Positive atoms are semi-decidable
by searching the same primitive recursive stages for their first appearance. -/
namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO Calibration
open scoped Classical
noncomputable section
variable {K r : Nat} {A : Type} [Primcodable A]

def advance (K r t : Nat) (D : Data) : Data :=
  let a := Source.schedule t
  execute K (r+1) D a.k a.p a.c a.u

theorem pr_execute (K r : Nat) {D : A → Data} {i p x y : A → Nat}
    (h : Primrec D) (j : Primrec i) (v : Primrec p) (a : Primrec x) (b : Primrec y) :
    Primrec fun z => execute K r (D z) (i z) (p z) (x z) (y z) := by
  have q := (primrec_unpack K).comp v
  exact Primrec.ite (pr_enabled h j q a b) (pr_apply (Primrec.const r) h j q a b)
    (pr_apply (Primrec.const r) h (Primrec.const 0) (Primrec.const (high K Nat))
      (Primrec.const 0) (Primrec.const 1))

theorem pr_advance (K r : Nat) : Primrec₂ (advance K r) := by
  have a := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Nat × Data => z.1) from Primrec.fst)
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have u := pr_execute (A:=Nat × Data) K (r+1) Primrec.snd (Primrec.fst.comp a) (Primrec.fst.comp b)
    (Primrec.fst.comp c) (Primrec.snd.comp c)
  exact Primrec₂.mk u

theorem pr_stage (K r : Nat) : Primrec (fun m => data (atTime K r m)) := by
  refine (Primrec.nat_rec₁ (data (start K (r+1))) (pr_advance K r)).of_eq ?_
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change advance K r m (Nat.rec (motive:=fun _ => Data)
      (data (start K (r+1))) (advance K r) m) = _
    rw [ih]
    exact execute_eq (run K r m) (Source.schedule m)

theorem pr_held (K r : Nat) {m i : A → Nat} {q : A → Key K Nat} {x y : A → Nat}
    (hm : Primrec m) (hi : Primrec i) (hq : Primrec q) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => (atTime K r (m a)).Held (i a) (q a) (x a) (y a)) :=
  (pr_enabled ((pr_stage K r).comp hm) hi hq hx hy).of_eq (fun _ => enabled_data)

theorem pr_order (K r : Nat) : PrimrecRel (Lt K r) := by
  have m : Primrec (fun z : Nat × Nat => max z.1 z.2) := Primrec.nat_max
  have h := (pr_stage K r).comp m
  have p := Primrec.nat_lt.comp (pr_pos.comp h Primrec.fst) (pr_pos.comp h Primrec.snd)
  apply PrimrecPred.of_eq p
  rintro ⟨x,y⟩
  have a := born K r (max x y)
  rw [pos_data (lt_of_le_of_lt (le_max_left x y) a),
      pos_data (lt_of_le_of_lt (le_max_right x y) a)]
  exact (lt_iff _ _ _ _).symm

def presentation (K r : Nat) : Presentation :=
  Presentation.family (fun _ => Lt K r) ((pr_order K r).comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ => ordered K r) 0

theorem primitive (K r : Nat) : NoSearch (presentation K r).index :=
  Presentation.family_noSearch _ _ _ _

theorem otp (K r : Nat) : (presentation K r).otp = mu K (r+1) :=
  type_eq_mu K r

end
end OmegaY.PTO.Fair.Code
#print axioms OmegaY.PTO.Fair.Code.pr_order
#print axioms OmegaY.PTO.Fair.Code.pr_held
#print axioms OmegaY.PTO.Fair.Code.otp