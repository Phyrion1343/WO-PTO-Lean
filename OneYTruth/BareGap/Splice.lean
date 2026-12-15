import OneYTruth.BareGap.Board

/-! Every certificate gives an internal array extending the old labels in their transported positions. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Board
variable {B : Board N r} {W : Ledger M d (r+1)} {step : N → N → Prop}
  {z t u c v b w F : N} {k : Fin r}

theorem Copy.inverse (p : B.Copy d z t k b c u (M.atIndex F)) :
    ∃ g, Fn M g ∧ ∀ y, u ≤ y → y < B.width t →
      c ≤ g y ∧ g y < B.width z ∧ M.atIndex F (g y) = y := by
  let S := fun i j => u ≤ i → i < B.width t →
    c ≤ j ∧ j < B.width z ∧ M.atIndex F j = i
  have h : Bin M S := fun i j => ((M.K u).le i).imp ((i.lt (M.K _)).imp
    (((M.K c).le j).and ((j.lt (M.K _)).and (((M.K F).idx j).eq i))))
  apply M.pick h
  intro i
  by_cases q : u ≤ i ∧ i < B.width t
  · obtain ⟨a,l⟩ := p.onto i q.1 q.2
    exact ⟨a,fun _ _ => l⟩
  exact ⟨0,fun l t => (q ⟨l,t⟩).elim⟩

theorem Copy.splice (p : B.Copy d z t k b c u (M.atIndex F)) (h : B.Shape z)
    (a : Response M d W.L W.R k.castSucc b c u v w)
    (o : Inc M W.L (B.width z) v) :
    ∃ j, Inc M W.L (B.width t) j ∧ (∀ x, x < u → M.atIndex j x = M.atIndex w x) ∧
      ∀ x, x < B.width z → M.atIndex j (M.atIndex F x) = M.atIndex v x := by
  obtain ⟨g,D,inv⟩ := p.inverse
  obtain ⟨_,cu,un⟩ := h _ _ _ _ p.paid
  let f := M.atIndex F
  have cn := cu.trans un
  have uf : u < B.width t := p.cut ▸ p.slot _ cn
  let l := fun i => if i < u then M.atIndex w i else M.atIndex v (g i)
  have dl : Fn M l := Fn.choose (M.idFn.lt (M.K u)) ((M.K w).idx M.idFn) ((M.K v).idx D)
  obtain ⟨j,e⟩ := M.collect dl (B.width t)
  have pre (x) (m : x < u) := (e x (m.trans uf)).trans (show l x = _ from if_pos m)
  have old (x) (m : x < B.width z) : M.atIndex j (f x) = M.atIndex v x := by
    by_cases zc : x < c
    · rw [show f x = x from p.pin x zc,pre _ (zc.trans cu),a.same zc]
    have up : u ≤ f x := by
      rw [← p.cut]
      rcases (le_of_not_gt zc).eq_or_lt with rfl|lt
      · exact le_rfl
      exact (p.strict _ _ lt m).le
    have q := p.slot x m
    obtain ⟨_,bd,eq⟩ := inv (f x) up q
    have fg : g (f x) = x := by
      rcases lt_trichotomy (g (f x)) x with lt|eq|lt
      · exact ((p.strict _ _ lt m).ne eq).elim
      · exact eq
      exact ((p.strict _ _ lt bd).ne eq.symm).elim
    rw [e _ q,show l (f x) = _ from if_neg up.not_gt,fg]
  refine ⟨j,?_,pre,old⟩
  intro x y xy yt
  rcases lt_or_ge y u with ly|ly
  · rw [pre _ (xy.trans ly),pre _ ly]
    exact a.order xy ly
  obtain ⟨j',cj,zj,rfl⟩ := p.onto _ ly yt
  rw [old _ zj]
  rcases lt_or_ge x u with lx|lx
  · rw [pre _ lx]
    rcases cj.eq_or_lt with rfl|lt
    · exact a.bound lx
    exact W.trans (a.bound lx) (o lt zj)
  obtain ⟨i,_,zi,rfl⟩ := p.onto _ lx (xy.trans yt)
  rw [old _ zi]
  apply o _ zj
  by_contra! b
  rcases b.eq_or_lt with rfl|lt
  · exact lt_irrefl _ xy
  exact (p.strict _ _ lt zi).asymm xy

def Below (B : Board N r) (W : Ledger M d (r+1)) (z v l : N) :=
  ∀ x, x < B.width z → W.L (M.atIndex v x) l

theorem Draw.fire (q : B.Draw W z v) (laws : B.Rules M d step) (p : B.Fire M d z t)
    {l : N} (low : B.Below W z v l) :
    ∃ w, B.Draw W t w ∧ B.Below W t w l := by
  obtain ⟨k,b,c,u,F,p⟩ := p
  have h := laws.shape z q.live
  obtain ⟨bc,cu,un⟩ := h _ _ _ _ p.paid
  obtain ⟨w,a⟩ := W.reply bc cu
    (fun _ _ l n => q.order l ((M.lt_next_iff.mp n).trans_lt un)) (q.atom p.paid)
  obtain ⟨j,o,pre,old⟩ := p.splice h a q.order
  have atOld {i a x y q'} (e : B.edge z i q' x y) (l : a ≤ M.atIndex F q') :
      W.R i.castSucc (M.atIndex j a) (M.atIndex j (M.atIndex F x))
        (M.atIndex j (M.atIndex F y)) := by
    obtain ⟨qx,xy,yl⟩ := h _ _ _ _ e
    have xl := xy.trans yl
    have ql := qx.trans_lt xl
    rw [old _ xl,old _ yl]
    apply W.weaken (b := M.atIndex v q') _ (q.atom e)
    intro _
    rw [← old _ ql]
    exact l.eq_or_lt.imp (congrArg _) fun lt => o lt (p.slot _ ql)
  have upper : B.Below W t j l := by
    intro y yt
    rcases lt_or_ge y u with yu|yu
    · rw [pre _ yu]
      exact W.trans (a.bound yu) (low c (cu.trans un))
    obtain ⟨x,_,xz,rfl⟩ := p.onto _ yu yt
    rw [old _ xz]
    exact low x xz
  refine ⟨j,⟨p.stays,o,?_⟩,upper⟩
  intro i l x y edge
  obtain ⟨lx,xy,_⟩ := laws.shape t p.stays _ _ _ _ edge
  rcases p.recover _ _ _ _ edge with ⟨yu,b⟩|⟨q',h',j',b,rfl,rfl,z'⟩|⟨b₀,low,t⟩
  · rw [pre _ (lx.trans_lt (xy.trans yu)),pre _ (xy.trans yu),pre _ yu]
    exact a.inner lx xy yu (q.atom b)
  · exact atOld b z'
  have xu := (h _ _ _ _ b₀).2.1
  have cheap : Cheap d i.castSucc l k.castSucc b := by
    rcases low with l|⟨rfl,d,l⟩
    · exact .inl l
    exact .inr ⟨rfl,d,l⟩
  have link : W.R i.castSucc (M.atIndex j l) (M.atIndex j x) (M.atIndex j (M.atIndex F c)) := by
    rw [pre _ (lx.trans_lt xu),pre _ xu,old _ (cu.trans un)]
    exact a.ends lx xu cheap (q.atom b₀)
  rcases t with rfl|⟨q',j',b',rfl,z'⟩
  · exact link
  exact W.chain link (atOld b' z')

#print axioms Draw.fire
end Board

end OneY.PairPTO.ACA.Geo.Mixed
