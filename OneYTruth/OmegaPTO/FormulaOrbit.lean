import OneYTruth.OmegaPTO.FormulaAdvance

/-! Internal definability of all stage labelings, followed by least choice
and induction along the limit order. Nonstandard stage numbers are allowed. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N} {A : Plan N}
  {K r : N} {L J : N → N → Prop} {R : N → N → N → N → Prop}
  (W : Target M K r L R) (h : A.Internal M)
include W h

omit h in
theorem reads_def {f l p x y : N → N} (df : Fn M f) (dl : Fn M l) (dp : Fn M p)
    (dx : Fn M x) (dy : Fn M y) :
    Ad M (fun i => Reads M K R (f i) (l i) (p i) (x i) (y i)) := by
  apply M.all (p:=fun i q => Lift M K (f i) (p i) q →
    R (l i) q (M.atIndex (f i) (x i)) (M.atIndex (f i) (y i)))
  intro i q di dq
  exact (lift_def M K (df.comp di) (dp.comp di) dq).imp
    (W.atom_def (dl.comp di) dq ((df.idx dx).comp di) ((df.idx dy).comp di))

theorem maps : Bin M (Maps M K L R A) := by
  intro t b ht hb
  apply Ad.and
  · apply M.all (p := fun i x => ∀ y, x < y → y < A.width (t i) →
      L (M.atIndex (b i) x) (M.atIndex (b i) y))
    intro i x hi hx
    apply M.all (p := fun j y => x j < y → y < A.width (t (i j)) →
      L (M.atIndex (b (i j)) (x j)) (M.atIndex (b (i j)) y))
    intro j y hj hy
    have u := hi.comp hj
    have v := hb.comp u
    exact ((hx.comp hj).lt hy).imp ((hy.lt (h.width.comp (ht.comp u))).imp
      (W.order_def (v.idx (hx.comp hj)) (v.idx hy)))
  · apply M.all (p := fun i l => ∀ p x y, A.edge (t i) l p x y →
      Reads M K R (b i) l p x y)
    intro i l hi hl
    apply M.all (p := fun j p => ∀ x y, A.edge (t (i j)) (l j) p x y →
      Reads M K R (b (i j)) (l j) p x y)
    intro j p hj hp
    apply M.all (p := fun k x => ∀ y, A.edge (t (i (j k))) (l (j k)) (p k) x y →
      Reads M K R (b (i (j k))) (l (j k)) (p k) x y)
    intro k x hk hx
    apply M.all (p := fun s y => A.edge (t (i (j (k s)))) (l (j (k s))) (p (k s)) (x s) y →
      Reads M K R (b (i (j (k s)))) (l (j (k s))) (p (k s)) (x s) y)
    intro s y hs hy
    have ks := hk.comp hs
    have js := hj.comp ks
    have u := hi.comp js
    have v := hb.comp u
    exact (h.edge (ht.comp u) (hl.comp js) (hp.comp ks) (hx.comp hs) hy).imp
      (reads_def W v (hl.comp js) (hp.comp ks) (hx.comp hs) hy)

theorem iterate (a : Valid A M.S M.atIndex K r J) :
    ∃ f, Fn M f ∧ (∀ t, Maps M K L R A t (f t)) ∧ ∀ t, A.Ext M t (f t) (f (M.S t)) := by
  let p := fun i => Maps M K L R A (M.left i) (M.right i)
  let r := fun i j => M.S (M.left i) = M.left j ∧ A.Ext M (M.left i) (M.right i) (M.right j)
  have dl : Fn M M.left := M.left_fn
  have dr : Fn M M.right := M.right_fn
  have admiss : Ad M p := maps W h dl dr
  have defr : Bin M r := fun di dj =>
    ((dl.comp di).succ.eq (dl.comp dj)).and (h.ext (dl.comp di) (dr.comp di) (dr.comp dj))
  have live (i : N) (hi : p i) : ∃ j, r i j ∧ p j := by
    obtain ⟨v,m,e⟩ := a.advance W hi
    refine ⟨M.pair (M.S (M.left i)) v,?_⟩
    simp [p,r,M.fst,M.snd,m,e]
  obtain ⟨b,hb⟩ := a.first W
  have start : p (M.pair 0 b) := by simp [p,M.fst,M.snd,hb]
  obtain ⟨g,dg,g0,pg,step⟩ := M.orbit admiss defr live start
  have time (t : N) : M.left (g t) = t := by
    apply M.ind ((dl.comp dg).eq M.idFn) _ _ t
    · rw [g0,M.fst]
    · intro i ih
      exact (step i).1.symm.trans (congrArg M.S ih)
  refine ⟨_,dr.comp dg,fun t => ?_,fun t => ?_⟩
  · have e : Maps M K L R A (M.left (g t)) (M.right (g t)) := pg t
    rwa [time] at e
  · have e := (step t).2
    rwa [time] at e

theorem embedding (a : Valid A M.S M.atIndex K r J) :
    ∃ f, Fn M f ∧ ∀ i j, J i j → L (f i) (f j) := by
  have alive : Bin M (fun i t => i < A.width t) := fun hi ht => hi.lt (h.width.comp ht)
  obtain ⟨s,ds,born⟩ := M.pick alive a.born
  obtain ⟨b,db,maps,step⟩ := iterate W h a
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

theorem pullback (a : Valid A M.S M.atIndex K r J) (wo : TI M L) :
    TI M J := by
  obtain ⟨f,df,lt⟩ := embedding W h a
  intro p hp prog i
  have defn : Ad M (fun x => ∀ j, f j = x → p j) :=
    M.all (p := fun x j => f j = x → p j)
      (fun hx hj => ((df.comp hj).eq hx).imp (hp.subst hj))
  have all := wo _ defn (by
    rintro x ih j rfl
    exact prog j (fun k kj => ih _ (lt k j kj) k rfl))
  exact all (f i) i rfl

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.pullback
