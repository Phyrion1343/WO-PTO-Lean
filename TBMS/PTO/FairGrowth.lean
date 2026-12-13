import TBMS.PTO.FairEmbed
import TBMS.PTO.FairWitness
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic.FinCases

/-! Static reflection produces arbitrary finite chains of lower level
senders. At level q their order-theoretic contribution is at least
ω to the power of the rank of q, above any specified earlier point. -/
namespace TBMS.PTO
open Ordinal
open scoped Ordinal
noncomputable section

variable {L M : Nat → Nat → Prop} {X : Type} {R : X → X → Prop}

namespace Static

def restrict (W : Static M R) (e : L ↪r M) : Static L R where
  edge q := W.edge (e q)
  p := W.p
  E := W.E
  lt := W.lt
  valid := W.valid
  weaken := fun h l => W.weaken h (e.map_rel_iff.mpr l)
  trans := W.trans
  initial := fun q => W.initial (e q)
  reflect := by
    intro n f c i u qs s b h
    obtain ⟨g,t,d,a,k,l⟩ := W.reflect f c (qs.image e) s b h
    exact ⟨g,t,d,a,fun j v => k _ (Finset.mem_image_of_mem e v),
      fun j v p => l _ (Finset.mem_image_of_mem e v) (e.map_rel_iff.mpr p)⟩

variable (W : Static L R) {x y : X} {q h : Nat}

theorem positive [IsWellOrder X R] (edge : W.edge q x y) : 0 < typein R x := by
  obtain ⟨g,_,b,_⟩ := W.reflect (fun _ : Fin 1 => x) 0 ∅
    (fun a b l => (l.ne (Subsingleton.elim a b)).elim) (fun _ => W.valid edge) edge
  exact (show (0 : Ordinal) ≤ typein R (g 0) from bot_le).trans_lt ((typein_lt_typein _).mpr (b 0))

theorem send [IsWellOrder X R] (edge : W.edge q x y) (l : L h q)
    {a : Ordinal} (b : a < typein R x) :
    ∃ v, a < typein R v ∧ W.edge h v x := by
  obtain ⟨t,rfl⟩ := typein_surj R (b.trans (typein_lt_type _ _))
  let f : Fin 2 → X := fun k => if k.val = 0 then t else x
  have tx := (typein_lt_typein R).mp b
  have inc (i j : Fin 2) (d : i < j) : R (f i) (f j) := by
    rw [show i = 0 from Fin.ext (by omega),show j = 1 from Fin.ext (by omega)]
    exact tx
  have bd (i : Fin 2) : R (f i) y := by
    fin_cases i
    · exact _root_.trans tx (W.valid edge)
    · exact W.valid edge
  obtain ⟨g,m,_,fix,_,last⟩ := W.reflect f 1 {h} inc bd edge
  have t0 : g 0 = t := fix 0 (by decide)
  have g01 := m 0 1 (by decide)
  rw [t0] at g01
  exact ⟨g 1,(typein_lt_typein R).mpr g01,last h (by simp) l 1 (W.weaken edge l)⟩

variable [IsWellOrder Nat L] [IsWellOrder X R]

theorem tail (edge : W.edge q x y) {a : Ordinal} (l : a < typein R x) :
    a + ω ^ typein L q ≤ typein R x := by
  induction q using (IsWellFounded.wf (r:=L)).induction generalizing x y a with
  | h q ih =>
    by_cases e : typein L q = 0
    · rw [e,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr l
    have result : ω ^ typein L q ≤ typein R x - a := by
      apply le_of_forall_lt
      intro o ho
      obtain ⟨v,qv,n,small⟩ := (lt_omega0_opow e).mp ho
      obtain ⟨h,rfl⟩ := typein_surj L (qv.trans (typein_lt_type _ _))
      have hq := (typein_lt_typein L).mp qv
      have many (m : Nat) : a + ω ^ typein L h * m < typein R x := by
        induction m with
        | zero => simpa using l
        | succ m hm =>
          obtain ⟨z,b,p⟩ := W.send edge hq hm
          rw [Nat.cast_add_one,mul_add_one,← add_assoc]
          exact (ih h hq p b).trans_lt ((typein_lt_typein R).mpr (W.valid p))
      have lt := many n
      exact small.trans ((add_lt_add_iff_left a).mp (lt.trans_eq
        (Ordinal.add_sub_cancel_of_le l.le).symm))
    exact ((add_le_add_iff_left a).mpr result).trans_eq (Ordinal.add_sub_cancel_of_le l.le)

theorem bound {a : Ordinal} (l : a < type L) : ω ^ a ≤ typein R W.p := by
  obtain ⟨q,rfl⟩ := typein_surj L l
  simpa using W.tail (W.initial q) (W.positive (W.initial q))

include W in
theorem strict : type L < type R := by
  have e : type L ≤ typein R W.E := by
    apply le_of_forall_lt
    intro a l
    exact (show a ≤ ω ^ a from (isNormal_opow one_lt_omega0).strictMono.le_apply).trans_lt
      ((W.bound l).trans_lt ((typein_lt_typein R).mpr W.lt))
  exact e.trans_lt (typein_lt_type _ _)

end Static

namespace Fair

theorem growth (L : Nat → Nat → Prop) [IsWellOrder Nat L] [IsWellOrder Nat (Lt L)] :
    type L < type (Lt L) := (witness L).strict

theorem monotone [IsWellOrder Nat L] [IsWellOrder Nat M]
    [IsWellOrder Nat (Lt L)] [IsWellOrder Nat (Lt M)] (l : type L ≤ type M) :
    type (Lt L) ≤ type (Lt M) := by
  obtain ⟨e⟩ := type_le_iff'.mp l
  exact type_le_iff'.mpr (embed ((witness M).restrict e))

end Fair
end
end TBMS.PTO
#print axioms TBMS.PTO.Static.bound
#print axioms TBMS.PTO.Fair.growth
#print axioms TBMS.PTO.Fair.monotone
