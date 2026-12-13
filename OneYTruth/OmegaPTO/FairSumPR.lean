import OneYTruth.OmegaPTO.FairProgram

/-! Primitive recursive comparison for the single sum of all fair
orders at one fixed key arity, jointly recursive in the band number. -/
namespace OmegaY.PTO.Fair
open Keys OneY.PairPTO
open scoped Classical

def sequence (K x y : Nat) := x.unpair.1 < y.unpair.1 ∨
  x.unpair.1 = y.unpair.1 ∧ Lt K x.unpair.1 x.unpair.2 y.unpair.2

namespace Code

theorem initial_pr (K : Nat) : Primrec (fun r => data (start K (r+1))) := by
  apply pr_store (r:=Nat.succ) (n:=fun _ => 2) (f:=fun _ => id)
    (M:=fun r => seed K (r+1)) Primrec.succ (Primrec.const _) Primrec₂.right
  have a : Primrec (fun z : Atom × Nat => z.1) := Primrec.fst
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  exact (Primrec.nat_lt.comp (Primrec.fst.comp a) (Primrec.succ.comp Primrec.snd)).and
    (((primrec_fits K).comp ((primrec_unpack K).comp (Primrec.fst.comp b)) (Primrec.fst.comp c)).and
      ((Primrec.eq.comp (Primrec.fst.comp c) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.snd.comp c) (Primrec.const 1))))

theorem advance_pr (K : Nat) : Primrec₂ (fun r (p : Nat × Data) => advance K r p.1 p.2) := by
  have a := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Nat × Nat × Data => z.2.1) from Primrec.fst.comp Primrec.snd)
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have h := Primrec.snd.comp (Primrec.snd : Primrec (fun z : Nat × Nat × Data => z.2))
  have r := Primrec.succ.comp (Primrec.fst : Primrec (fun z : Nat × Nat × Data => z.1))
  have k := Primrec.fst.comp a
  have t := (primrec_unpack K).comp (Primrec.fst.comp b)
  have x := Primrec.fst.comp c
  have y := Primrec.snd.comp c
  exact Primrec₂.mk (Primrec.ite (pr_enabled h k t x y) (pr_apply r h k t x y)
    (pr_apply r h (Primrec.const 0) (Primrec.const (high K Nat)) (Primrec.const 0) (Primrec.const 1)))

theorem uniform (K : Nat) : Primrec₂ (fun r t => data (atTime K r t)) := by
  refine (Primrec.nat_rec (initial_pr K) (advance_pr K)).of_eq ?_
  intro r t
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance K r t (Nat.rec (motive:=fun _ => Data)
      (data (start K (r+1))) (advance K r) t) = _
    rw [ih]
    exact execute_eq (run K r t) (Source.schedule t)

theorem uniform_lt (K : Nat) {A : Type} [Primcodable A] {r x y : A → Nat}
    (hr : Primrec r) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun z => Lt K (r z) (x z) (y z)) := by
  have h := (uniform K).comp hr (Primrec.nat_max.comp hx hy)
  apply (Primrec.nat_lt.comp (pr_pos.comp h hx) (pr_pos.comp h hy)).of_eq
  intro z
  have a := born K (r z) (max (x z) (y z))
  rw [pos_data (lt_of_le_of_lt (le_max_left _ _) a),
      pos_data (lt_of_le_of_lt (le_max_right _ _) a)]
  exact (lt_iff _ _ _ _).symm

theorem sequence_pr (K : Nat) : PrimrecRel (sequence K) := by
  have a := Primrec.unpair.comp (Primrec.fst : Primrec (fun z : Nat × Nat => z.1))
  have b := Primrec.unpair.comp (Primrec.snd : Primrec (fun z : Nat × Nat => z.2))
  have x := Primrec.fst.comp a
  have y := Primrec.fst.comp b
  exact (Primrec.nat_lt.comp x y).or ((Primrec.eq.comp x y).and
    (uniform_lt K x (Primrec.snd.comp a) (Primrec.snd.comp b)))

end Code
end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Code.sequence_pr
