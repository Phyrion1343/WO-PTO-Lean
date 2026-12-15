import OneYTruth.BareGap.Cut
import OneYTruth.Gap.Conventions

/-! # Unconditional comparisons with the previously formalized G₁
No coefficient is identified with the omega multiple here. The large
theory supplies every fixed smaller open graph by restriction. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct PacketTower Levels
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n m : ℕ}

theorem Global.restrict (p : Global H n) (hm : 0 < m) (l : m ≤ n) : Global H m := by
  rcases l.eq_or_lt with rfl|lt
  · exact p
  obtain ⟨N,c,g,z,hN,op,s,anchor⟩ := p
  obtain ⟨b,num,_⟩ := Check.in_omega H m
  have mb := HeadClock.num_mem H num hN lt
  have non := above_height H hN (by omega) op
  obtain ⟨v,w,r⟩ := anchor.resolve_left (fun e => Canonical.irreflexive H _ (e.1 ▸ non))
  obtain ⟨A⟩ := chart op
  obtain ⟨a,hz,e⟩ := zero H
  obtain ⟨x,t⟩ := A.total b a ⟨mb,H.height_ord.1 _ (Canonical.omega_below H) _ hz⟩
  have mx := (A.clean.typed t).2
  have small := HeadClock.cut_product H A op.1 op.2.1 t e
  obtain ⟨k,f,sl,h,_⟩ := s.cut H mx
  have non' : ¬Vacant V x := by
    obtain ⟨B⟩ := chart small
    obtain ⟨j,jp,_⟩ := Check.in_omega H 0
    obtain ⟨_,t⟩ := B.total j H.omega ⟨HeadClock.num_mem H jp num hm,Canonical.omega_below H⟩
    exact fun q => q _ (B.clean.typed t).2
  obtain ⟨g',s',eq⟩ := drop_last H h (prod_open small (height_open H)) non'
  refine ⟨_,_,_,_,num,small,s',?_⟩
  rcases Nat.eq_or_lt_of_le hm with en|lt'
  · subst m
    have ex := one_right H num small
    obtain ⟨p,q,r'⟩ := h.2.2.2.2
    have b := (sl.same (.inr ex.symm) _ _ _).mp r
    exact .inl ⟨ex,(h.2.2.2.1 _ _ _ _ r').2.1 _ _ _
      (show Levels.Row V k x H.carrier v w from ex.symm ▸ b) |>.1.symm⟩
  have m := above_height H num lt' small
  exact .inr ⟨_,_,(eq _ m _ _ _).mp ((sl.same (.inl m) _ _ _).mp r)⟩

theorem global_mono (hm : 0 < m) (l : m ≤ n) : pto (plus m) ≤ pto (plus n) :=
  pto_le fun Q p => otp_le ((plus_iff n Q).mpr
    fun M h => (plus_iff m Q).mp p M (h.restrict hm l))

theorem of_G1 (M : Thin.Model true 0 V) (hn : 0 < n) : Global M.toHeadData n := by
  let H := M.toHeadData
  obtain ⟨z,hz,_⟩ := Check.in_omega H n
  obtain ⟨N,hN,num⟩ := Check.in_omega H (n+1)
  obtain ⟨d,f,b,c,s,u,t,g,l,layout,h,v,w,r,_⟩ := concrete M ⟨N,num⟩
  obtain ⟨pw,x,y,a,L,hx,_,prod,sum,mul⟩ := layout.2.2.1
  obtain rfl := unit_power H pw
  obtain ⟨j,hj,_⟩ := Check.in_omega H 0
  have m : Mem V z N := HeadClock.num_mem H hz hN (Nat.lt_succ_self n)
  have b' := prod_right H prod (HeadClock.num_mem H hj hx (by decide))
  exact smaller_global H hn hz (sum_left H sum _ (b' _ m)) mul h r

theorem comparison_G1 (hn : 0 < n) {Q : Declared.Order} (p : proves (plus n) Q) :
    Original.proves 0 Q := by
  apply (proof_iff (Γ := Thin.theory true 0) (fun _ h => Sentences.first h) Q).mpr
  intro U _ V h
  obtain ⟨M⟩ := model_iff.mp h
  let G : Ground V := ⟨M.toHeadData,M.ac,M.hc,M.vl,M.no⟩
  exact (valid_wo M.toHeadData _).mpr ((plus_iff _ _).mp p G (of_G1 M hn))

theorem global_le_G1 (hn : 0 < n) : pto (plus n) ≤ Original.G 1 (by decide) :=
  pto_le fun _ p => Original.rank_le (comparison_G1 hn p)

theorem global_lt_omega (hn : 0 < n) : pto (plus n) < omegaType :=
  (global_le_G1 hn).trans_lt Original.G1_lt_omega

#print axioms global_mono
#print axioms global_le_G1
#print axioms global_lt_omega
end OmegaY.PTO.Gap.Thin.Bare
