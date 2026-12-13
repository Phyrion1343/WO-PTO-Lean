import OneYTruth.OmegaPTO.FormulaLabel

/-! Extending a coded stage labeling. A retained atom uses the original
key and a key living at the new positions. The permitted weakening
happens *after* transporting the finite coordinates. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo
open OneY.PairPTO.ACA.Geo.Plan (Fixed)

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {K r : N} {L J : N → N → Prop} {R : N → N → N → N → Prop}
  {A : Plan N} {t f : N} (W : Target M K r L R)
include W

theorem Valid.first (a : Valid A M.S M.atIndex K r J) : ∃ f, Maps M K L R A 0 f := by
  obtain ⟨u,v,uv,init⟩ := W.seed
  obtain ⟨c,hc,_⟩ := M.append 0 0 u
  obtain ⟨f,hf,pre⟩ := M.append c (M.S 0) v
  have zero := (pre _ (M.lt_next 0)).trans hc
  have small {x y : N} (lt : x < y) (h : y < A.width 0) : x = 0 ∧ y = M.S 0 := by
    rw [a.seed] at h
    have eq := le_antisymm (M.lt_next_iff.mp h)
      ((M.next _ _).mpr (lt_of_le_of_lt (M.zero _) lt))
    rw [eq] at lt
    exact ⟨le_antisymm (M.lt_next_iff.mp lt) (M.zero _),eq⟩
  refine ⟨f,?_,?_⟩
  · intro x y lt h
    obtain ⟨rfl,rfl⟩ := small lt h
    rw [zero,hf]
    exact uv
  · intro l p x y edge
    obtain ⟨lay,fit,xy,yn⟩ := a.shape _ _ _ _ _ edge
    obtain ⟨rfl,rfl⟩ := small xy yn
    exact init f l p zero hf lay fit

theorem Valid.advance (a : Valid A M.S M.atIndex K r J) (w : Maps M K L R A t f) :
    ∃ b, Maps M K L R A (M.S t) b ∧ A.Ext M t f b := by
  obtain ⟨c,u,θ,k,d,s⟩ := a.step t
  have preInc : Inc M L (M.S u) f :=
    fun i j ij ju => w.1 i j ij ((M.lt_next_iff.mp ju).trans_lt s.valid)
  obtain ⟨g,inc,fix,low,copy,top⟩ := W.reflect u c k θ f s.cut preInc
    (a.shape _ _ _ _ _ s.pay).2.1 (w.2 _ _ _ _ s.pay)
  let z := fun i => if i < u then M.atIndex g i else M.atIndex f (M.atIndex d i)
  have dz : Fn M z := Fn.choose (M.idFn.lt (M.K u)) ((M.K g).idx M.idFn)
    ((M.K f).idx ((M.K d).idx M.idFn))
  obtain ⟨b,pack⟩ := M.collect dz (A.width (M.S t))
  have shift (i : N) (h : Fixed c u i) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex f (M.atIndex d i) := by
    rw [pack i ib]
    rcases h with ic|iu
    · simp [z,lt_trans ic s.cut,fix i ic,s.same i ic]
    · simp [z,iu]
  have pre (i : N) (iu : i < u) (ib : i < A.width (M.S t)) :
      M.atIndex b i = M.atIndex g i := (pack i ib).trans (if_pos iu)
  have sorted (x y : N) (xy : x < y) (yn : y < A.width (M.S t)) :
      L (M.atIndex b x) (M.atIndex b y) := by
    have xn := lt_trans xy yn
    by_cases yu : y < u
    · rw [pre _ (lt_trans xy yu) xn,pre _ yu yn]
      exact inc _ _ xy yu
    rw [shift _ (.inr yu) yn]
    have hy := s.after y yu yn
    by_cases xu : x < u
    · rw [pre _ xu xn]
      rcases eq_or_lt_of_le (le_of_not_gt hy.1) with e|l
      · rw [← e]
        exact low x xu
      · exact W.trans _ _ _ (low x xu) (w.1 _ _ l hy.2)
    · rw [shift _ (.inr xu) xn]
      exact w.1 _ _ (s.sorted x y xu xy yn) hy.2
  refine ⟨b,⟨sorted,?_⟩,?_⟩
  · intro l p x y e
    obtain ⟨_,fit,xy,yn⟩ := a.shape _ _ _ _ _ e
    have xn := lt_trans xy yn
    by_cases yu : y < u
    · have xu := lt_trans xy yu
      intro q h
      rw [pre _ xu xn,pre _ yu yn]
      exact copy _ _ _ _ fit xy yu (w.2 _ _ _ _ (s.copy _ _ _ _ e yu)) q
        (h.agree fit fun j jx => pre _ (jx.trans_lt xu) (jx.trans_lt xn))
    rcases s.recover _ _ _ _ e yu with ⟨old,v,q,vx,pv,fromOld,edge⟩|⟨rfl,xu,du,paid,ad⟩
    · apply W.weaken _ _ _ _ v _ _ sorted xn fit vx pv
      intro key lift
      rw [shift _ old xn,shift _ (.inr yu) yn]
      exact w.2 _ _ _ _ edge key
        (lift.old vx fromOld fun j jx h => shift j h (jx.trans_lt xn))
    · intro q h
      rw [pre _ xu xn,shift _ (.inr yu) yn,du]
      exact top _ _ _ fit xu ad (w.2 _ _ _ _ paid) q
        (h.agree fit fun j jx => pre _ (jx.trans_lt xu) (jx.trans_lt xn))
  · intro i hi
    have ni := lt_of_lt_of_le hi (le_of_not_gt (a.mono t (M.S t) (not_lt_of_ge (M.lt_next t).le)))
    obtain ⟨h,e⟩ := s.named _ hi
    unfold Plan.name
    rw [shift _ h (a.slot _ _ ni),e]

end OmegaY.PTO.Sentence.Local

#print axioms OmegaY.PTO.Sentence.Local.Valid.advance
