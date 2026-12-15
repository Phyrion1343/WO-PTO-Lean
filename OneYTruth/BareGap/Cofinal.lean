import OneYTruth.BareGap.Partial

/-! The two entry points of the sparse recursion rule. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}



namespace StepModel
variable [LinearOrder O] {B : Frame 0 r (m+1) N R O} {S : Signature 0 r (m+1)}
   (h : StepModel B S)

def atStage (B : Frame 0 r (m+1) N R O) (S : Signature 0 r (m+1)) (i : Fin r)
    (b : O) (a : Args (m+1) N R O) : Prop :=
  B.rel i (fun _ => b) a ↔
    (B.mask i (fun _ => b)).holds (a.put (K:=0) (fun _ => b)) (S.body i)

include h
theorem useAt (i : Fin r) (v : Val N R O) (a : Args (m+1) N R O) (b : O)
    (em : v.arg (params 0 (m+1)) = a) (et : v.ord 0 = b)
    (e : B.holds v (updateAt i (S.body i))) : atStage B S i b a := by
  have g : v.ord ∘ keys 0 = fun _ => b := funext fun j => by fin_cases j; exact et
  refine (read i v a b em g e).trans ((and_iff_right (h.diagonal _)).trans
    (Match.holds _ _ ?_))
  subst a
  constructor
  · intro x f
    have z : x < m+1 := S.closed i .num x f
    simp only [Args.put,dif_pos z,Val.arg,params,comp_apply]
  · intro x f
    have z : x < m+1 := S.closed i .set x f
    simp only [Args.put,dif_pos z,Val.arg,params,comp_apply]
  intro x f
  have z : x < 0+1+(m+1) := S.closed i .ord x f
  rcases x with _|x
  · exact et
  simp [Args.put,Val.arg,params,Nat.add_comm 1]
  omega

def blend {Z : Type} (s : ℕ) (a : ℕ → Z) (z : Fin (m+1) → Z) (x : ℕ) :=
  if x < s then a x else if h : x-s < m+1 then z ⟨x-s,h⟩ else z 0

theorem recursion (i : Fin r) (b : O) (live : active B i b) (a : Args (m+1) N R O) :
    atStage B S i b a := by
  obtain ⟨z,k⟩ := live
  let p := a.put (K:=0) (fun _ => b)
  let v : Val N R O :=
    ⟨blend (m+1) p.num z.num,blend (m+1) p.real z.real,blend (m+1+1) p.ord z.ord⟩
  have t : v.ord 0 = b := by simp [v,p,blend,Args.put]
  have e : v.arg (params 0 (m+1)) = a := by
    rw [← Args.put_params (fun _ : Fin 1 => b) a]
    simp only [Val.arg,Args.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> funext x <;> simp [v,blend,p,params,x.isLt,
      show 1+x.val < m+1+1 by omega]
  apply h.useAt i v a b e t
  apply (show B.holds v (seed i) → B.holds v _ from h.axioms _ (StepAx.supplied i) v)
  have l : v.ord ∘ keys 0 = fun _ => b := funext fun j => by fin_cases j; exact t
  rw [seed,Frame.holds,Frame.atom,l]
  convert k using 2
  cases z
  simp only [Val.arg,Args.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> funext x <;> simp [v,blend,x.isLt] <;> omega

theorem cofinal (i : Fin r) (b : O) (a : Args (m+1) N R O) :
    ∃ c, b < c ∧ atStage B S i c a := by
  let p := a.put (K:=0) (fun _ => b)
  let v := {p with ord := update p.ord (m+1+1) b}
  have z := h.axioms _ (StepAx.repeatAt i) v
  rw [again,F.ex_ord] at z
  obtain ⟨c,z⟩ := z
  rw [F.holds_both,Frame.holds,Frame.atom,h.lt] at z
  refine ⟨c,by simpa [v] using z.1,h.useAt i _ a _ ?_ (by simp) z.2⟩
  conv => rhs; rw [← Args.put_params (fun _ : Fin 1 => b) a]
  simp only [Val.arg,Args.mk.injEq]
  refine ⟨rfl,rfl,?_⟩
  funext x
  simp [params,v,p,Nat.add_comm 1]
  exact update_of_ne (by omega) _ _

end StepModel
end OmegaY.PTO.Gap.Aux.Joint.Sparse
