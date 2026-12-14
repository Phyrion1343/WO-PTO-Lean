import OneYTruth.Gap.CompTarget

/-! Finite propositional saturation. Only atoms need a simultaneous
interpretation at the final state. The trace of a decision moves to all
later states with the original signs. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


def Plain : F K r m → Prop
  | .atom _ => True
  | .imp p q => Plain p ∧ Plain q
  | .all _ _ _ => False

def expense : F K r m → ℕ
  | .imp p q => expense p + expense q + 2
  | _ => 0

def Trace (D : Data K r m R O W) (w : W) (v : Vals R O) : F K r m → Bool → Prop
  | .atom a,d => D.has w d v (.atom a)
  | .imp p q,false => Trace D w v p true ∧ Trace D w v q false
  | .imp p q,true => Trace D w v p false ∨ Trace D w v q true
  | .all _ _ _,_ => False

theorem trace_move {u : W} {f : Ren R O} (a : D.Push w u f) (ok : D.ok w v)
    (t : Trace D w v p d) : Trace D u (f.act v) p d := by
  induction p generalizing d with
  | atom x => exact a.has ok (show D.has _ _ _ (.atom x) from t)
  | all => exact t
  | imp p q ih jh =>
    cases d <;> simp only [Trace] at t ⊢
    · exact ⟨ih t.1,jh t.2⟩
    exact t.imp (fun z => ih z) (fun z => jh z)

theorem trace_real (B : Frame K r m ℕ R O)
    (sem : ∀ a d, D.has w d v (.atom a) → Claim.Signed d (B.atom v a))
    (t : Trace D w v p d) : Claim.Signed d (B.holds v p) := by
  induction p generalizing d with
  | atom x => exact sem x d t
  | all => exact False.elim t
  | imp p q ih jh =>
    cases d <;> simp only [Trace] at t
    · exact Claim.neg.mpr fun z => Claim.neg.mp (jh t.2) (z (Claim.pos.mp (ih t.1)))
    refine Claim.pos.mpr fun z => ?_
    rcases t with h | h
    · exact (Claim.neg.mp (ih h) z).elim
    exact Claim.pos.mp (jh h)

theorem Live.trace (ok : D.ok w v) (l : N.Live true (n+expense p) w)
    (pl : Plain p) (h : D.has w d v p) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ Trace D u (f.act v) p d := by
  induction p generalizing d w n v with
  | atom a =>
    exact ⟨w,⟨id,id⟩,⟨⟨fun z => z,fun _ z => z⟩,fun _ => rfl,fun _ _ z => z⟩,l,h⟩
  | all => exact False.elim pl
  | imp p q ih jh =>
    rw [expense,← Nat.add_assoc,← Nat.add_assoc] at l
    rw [Plain] at pl
    cases d
    · obtain ⟨_,_,a,k,hp,hq⟩ := l.negArrow ok h
      have i := k.lower (Nat.le_succ _)
      rw [Nat.add_right_comm] at i
      obtain ⟨_,_,c,j,t⟩ := ih (a.ok ok) i pl.1 hp
      obtain ⟨_,_,s,r,e⟩ := jh (c.ok (a.ok ok)) j pl.2 (c.has (a.ok ok) hq)
      refine ⟨_,_,(a.trans c).trans s,r,?_⟩
      rw [Trace]
      have moved := trace_move s.toPush (c.ok (a.ok ok)) t
      exact ⟨moved,e⟩
    obtain ⟨_,_,a,k,hp|hq⟩ := l.arrow ok h
    · obtain ⟨_,_,c,j,t⟩ := ih (a.ok ok)
        (k.lower (Nat.le_add_right (n + expense p) _)) pl.1 hp
      refine ⟨_,_,a.trans c,j,?_⟩
      rw [Trace]
      exact .inl t
    obtain ⟨_,_,c,j,t⟩ := jh (a.ok ok) (k.lower (show n + expense q ≤ _ by omega)) pl.2 hq
    refine ⟨_,_,a.trans c,j,?_⟩
    rw [Trace]
    exact .inr t
end Numeric
end OmegaY.PTO.Gap.Comp
