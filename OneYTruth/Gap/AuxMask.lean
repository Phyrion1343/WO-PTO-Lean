import OneYTruth.Gap.AuxRank
import OneYTruth.Gap.AuxRename

/-! Read the guarded recursion scheme as an equation on actual tuples. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}


namespace Frame
variable (B : Frame K r m N R O) (i : Fin r)

def mask (t : Keys K O) : Frame K r m N R O :=
  { B with rel := fun j u a => if j = i then
      (B.legal u ∧ B.earlier u t) ∧ B.rel j u a else B.rel j u a }

theorem guard (v : Val N R O) (p : F K r m) (c : p.clean) :
    B.holds v (p.guarded i (keys K)) ↔ (B.mask i (v.ord ∘ keys K)).holds v p := by
  induction p generalizing v with
  | atom a =>
    cases a <;> try rfl
    case call j u a =>
      by_cases e : j = i
      · simp only [F.guarded,if_pos e,F.holds_both,Frame.holds,Frame.atom,mask]
      · simp only [F.guarded,if_neg e,Frame.holds,Frame.atom,mask]
  | imp p q l r =>
    exact imp_congr (l v c.1) (r v c.2)
  | all s x p ih =>
    cases s
    · exact forall_congr' fun n => ih {v with num := update v.num x n} c.2
    · exact forall_congr' fun a => ih {v with real := update v.real x a} c.2
    · refine forall_congr' fun o => ?_
      have h := ih {v with ord := update v.ord x o} c.2
      have l := c.1 rfl
      have eq : update v.ord x o ∘ keys K = v.ord ∘ keys K := by
        funext j
        exact update_of_ne (by unfold keys; omega) _ _
      simp only [eq] at h
      exact h

end Frame

namespace Args

def put (t : Keys K O) (a : Args (m+1) N R O) : Val N R O where
  num x := if e : x < m+1 then a.num ⟨x,e⟩ else a.num 0
  real x := if e : x < m+1 then a.real ⟨x,e⟩ else a.real 0
  ord x := if e : x < K+1 then t ⟨x,e⟩ else
    if f : x-(K+1) < m+1 then a.ord ⟨x-(K+1),f⟩ else a.ord 0

@[simp] theorem put_keys (t : Keys K O) (a : Args (m+1) N R O) :
    (a.put t).ord ∘ keys K = t := by
  funext j
  simp [put,keys]; omega

@[simp] theorem put_params (t : Keys K O) (a : Args (m+1) N R O) :
    (a.put t).arg (params K (m+1)) = a := by
  cases a
  simp [put,params,Val.arg,comp_def]
  refine ⟨?_,?_,?_⟩ <;> funext i <;> split_ifs <;> first | rfl | omega

end Args

theorem Good.recursion {S : Signature K r (m+1)} {B : Frame K r (m+1) N R O}
    [LinearOrder O] (h : Good B S) (i : Fin r) (t : Keys K O) (a : Args (m+1) N R O) :
    B.rel i t a ↔ B.legal t ∧ (B.mask i t).holds (a.put t) (S.body i) := by
  have e := h.sat _ (Axiom.recurs i) (a.put t)
  rw [F.recursion,F.holds_iff,F.holds_both,Frame.holds,Frame.atom,Frame.holds,Frame.atom,
    Frame.guard _ _ _ _ (S.clean _),Args.put_params,Args.put_keys] at e
  exact e

#print axioms Good.recursion
end OmegaY.PTO.Gap.Aux
