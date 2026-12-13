import OneYTruth.ACA.GeoMaps

/-! The least-choice construction runs through every internal stage.
Order preservation is independent of the first stage selected for each
point, because name values are stable throughout all later stages. -/
namespace OneY.PairPTO.ACA.Geo.Plan
variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {A : Plan N} {W : Label M} {L : N → N → Prop}

namespace Internal
variable (h : A.Internal M)
include h

theorem maps : Bin M (A.Maps W) := by
  intro t b ht hb
  apply Ad.and
  · apply M.all (p := fun i x => ∀ y, x < y → y < A.width (t i) →
      W.L (M.atIndex (b i) x) (M.atIndex (b i) y))
    intro i x hi hx
    apply M.all (p := fun j y => x j < y → y < A.width (t (i j)) →
      W.L (M.atIndex (b (i j)) (x j)) (M.atIndex (b (i j)) y))
    intro j y hj hy
    have u := hi.comp hj
    have v := hb.comp u
    exact ((hx.comp hj).lt hy).imp ((hy.lt (h.width.comp (ht.comp u))).imp
      (W.order_def (v.idx (hx.comp hj)) (v.idx hy)))
  · apply M.all (p := fun i l => ∀ p x y, A.edge (t i) l p x y →
      W.R l (M.atIndex (b i) p) (M.atIndex (b i) x) (M.atIndex (b i) y))
    intro i l hi hl
    apply M.all (p := fun j p => ∀ x y, A.edge (t (i j)) (l j) p x y →
      W.R (l j) (M.atIndex (b (i j)) p) (M.atIndex (b (i j)) x) (M.atIndex (b (i j)) y))
    intro j p hj hp
    apply M.all (p := fun k x => ∀ y, A.edge (t (i (j k))) (l (j k)) (p k) x y →
      W.R (l (j k)) (M.atIndex (b (i (j k))) (p k)) (M.atIndex (b (i (j k))) x)
        (M.atIndex (b (i (j k))) y))
    intro k x hk hx
    apply M.all (p := fun s y => A.edge (t (i (j (k s)))) (l (j (k s))) (p (k s)) (x s) y →
      W.R (l (j (k s))) (M.atIndex (b (i (j (k s)))) (p (k s)))
        (M.atIndex (b (i (j (k s)))) (x s)) (M.atIndex (b (i (j (k s)))) y))
    intro s y hs hy
    have ks := hk.comp hs
    have js := hj.comp ks
    have u := hi.comp js
    have v := hb.comp u
    exact (h.edge (ht.comp u) (hl.comp js) (hp.comp ks) (hx.comp hs) hy).imp
      (W.atom_def (hl.comp js) (v.idx (hp.comp ks)) (v.idx (hx.comp hs)) (v.idx hy))

theorem named {t f i : N → N} (ht : Fn M t) (hf : Fn M f) (hi : Fn M i) :
    Fn M (fun j => A.name M (t j) (f j) (i j)) :=
  hf.idx (h.pos ht hi)

theorem ext {t f g : N → N} (ht : Fn M t) (hf : Fn M f) (hg : Fn M g) :
    Ad M (fun j => A.Ext M (t j) (f j) (g j)) := by
  apply M.all (p := fun j i => i < A.width (t j) →
    A.name M (M.S (t j)) (g j) i = A.name M (t j) (f j) i)
  intro j i hj hi
  have u := ht.comp hj
  exact (hi.lt (h.width.comp u)).imp
    ((h.named u.succ (hg.comp hj) hi).eq (h.named u (hf.comp hj) hi))

theorem iterate (a : A.Valid M.S M.atIndex L W.layer) :
    ∃ f, Fn M f ∧ (∀ t, A.Maps W t (f t)) ∧ ∀ t, A.Ext M t (f t) (f (M.S t)) := by
  let p := fun i => A.Maps W (M.left i) (M.right i)
  let r := fun i j => M.S (M.left i) = M.left j ∧ A.Ext M (M.left i) (M.right i) (M.right j)
  have dl : Fn M M.left := M.left_fn
  have dr : Fn M M.right := M.right_fn
  have admiss : Ad M p := h.maps dl dr
  have defr : Bin M r := fun di dj =>
    ((dl.comp di).succ.eq (dl.comp dj)).and (h.ext (dl.comp di) (dr.comp di) (dr.comp dj))
  have live (i : N) (hi : p i) : ∃ j, r i j ∧ p j := by
    obtain ⟨v,m,e⟩ := a.advance hi
    refine ⟨M.pair (M.S (M.left i)) v,?_⟩
    simp [p,r,M.fst,M.snd,m,e]
  obtain ⟨b,hb⟩ := a.first
  have start : p (M.pair 0 b) := by simp [p,M.fst,M.snd,hb]
  obtain ⟨g,dg,g0,pg,step⟩ := M.orbit admiss defr live start
  have time (t : N) : M.left (g t) = t := by
    apply M.ind ((dl.comp dg).eq M.idFn) _ _ t
    · rw [g0,M.fst]
    · intro i ih
      exact (step i).1.symm.trans (congrArg M.S ih)
  refine ⟨_,dr.comp dg,fun t => ?_,fun t => ?_⟩
  · have e : A.Maps W (M.left (g t)) (M.right (g t)) := pg t
    rwa [time] at e
  · have e := (step t).2
    rwa [time] at e

theorem embedding (a : A.Valid M.S M.atIndex L W.layer) :
    ∃ f, Fn M f ∧ ∀ i j, L i j → W.L (f i) (f j) := by
  have alive : Bin M (fun i t => i < A.width t) := fun hi ht => hi.lt (h.width.comp ht)
  obtain ⟨s,ds,born⟩ := M.pick alive a.born
  obtain ⟨b,db,maps,step⟩ := h.iterate a
  let f := fun i => A.name M (s i) (b (s i)) i
  have stable (i t : N) (it : s i ≤ t) : A.name M t (b t) i = f i := by
    apply M.stable (h.named M.idFn db (M.K i)) (s i) _ t it
    intro j le
    exact step j i (lt_of_lt_of_le (born i) (le_of_not_gt (a.mono _ _ (not_lt_of_ge le))))
  refine ⟨f,h.named ds (db.comp ds) M.idFn,fun i j lt => ?_⟩
  let t := max (s i) (s j)
  have hi : s i ≤ t := le_max_left _ _
  have hj : s j ≤ t := le_max_right _ _
  have ix := lt_of_lt_of_le (born i) (le_of_not_gt (a.mono _ _ (not_lt_of_ge hi)))
  have jx := lt_of_lt_of_le (born j) (le_of_not_gt (a.mono _ _ (not_lt_of_ge hj)))
  rw [← stable i t hi,← stable j t hj]
  exact (maps t).1 _ _ (a.order t i j ix jx lt) (a.slot t j jx)

theorem pullback (a : A.Valid M.S M.atIndex L W.layer) (wo : TI M W.L) :
    TI M L := by
  obtain ⟨f,df,lt⟩ := h.embedding a
  intro p hp prog i
  have defn : Ad M (fun x => ∀ j, f j = x → p j) :=
    M.all (p := fun x j => f j = x → p j)
      (fun hx hj => ((df.comp hj).eq hx).imp (hp.subst hj))
  have all := wo _ defn (by
    rintro x ih j rfl
    exact prog j (fun k kj => ih _ (lt k j kj) k rfl))
  exact all (f i) i rfl

end Internal
end OneY.PairPTO.ACA.Geo.Plan

#print axioms OneY.PairPTO.ACA.Geo.Plan.Internal.pullback
