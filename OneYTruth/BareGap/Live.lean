import OneYTruth.BareGap.Splice

/-! Admissibility of the descent invariant. All quantifiers except the finite band conjunction are internal number quantifiers. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


theorem finite {I : Type} [Fintype I] {p : N → I → Prop}
    (h : ∀ i, Ad M (fun x => p x i)) : Ad M (fun x => ∀ i, p x i) := by
  classical
  have aux (s : Finset I) : Ad M (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact (M.idFn.eq M.idFn).of_eq fun _ => by simp
    | @insert i t _ ih => exact ((h i).and ih).of_eq fun _ => by simp
  simpa only [Finset.mem_univ,forall_const] using aux Finset.univ

namespace Board

variable {B : Board N r} {W : Ledger M d (r+1)} {step : N → N → Prop}
  {z t h v l : N → N}

theorem inc_def {L : N → N → Prop} (b : Bin M L) (p : Fn M z) (q : Fn M v) :
    Ad M (fun i => Inc M L (z i) (v i)) := by
  unfold Inc
  refine M.all ?_
  intro f x a c
  refine M.all ?_
  intro g y d e
  have w := q.comp (a.comp d)
  have j := c.comp d
  exact (j.lt e).imp ((e.lt (p.comp (a.comp d))).imp (b (w.idx j) (w.idx e)))

theorem Internal.draw (b : B.Internal M) (W : Ledger M d (r+1))
    (p : Fn M z) (q : Fn M v) : Ad M (fun i => B.Draw W (z i) (v i)) := by
  let edges := fun j (i : Fin r) => ∀ a x y, B.edge (z j) i a x y →
    W.R i.castSucc (M.atIndex (v j) a) (M.atIndex (v j) x) (M.atIndex (v j) y)
  have t : Ad M (fun j => ∀ i, edges j i) := by
    refine finite ?_
    intro i
    unfold edges
    refine M.all ?_
    intro f a hf ha
    refine M.all ?_
    intro g x hg hx
    refine M.all ?_
    intro k y hk hy
    have w := q.comp (hf.comp (hg.comp hk))
    have e := ha.comp (hg.comp hk)
    have u := hx.comp hk
    exact (b.edge i (p.comp (hf.comp (hg.comp hk))) e u hy).imp
      (W.edge_def i.castSucc (w.idx e) (w.idx u) (w.idx hy))
  refine ((b.mark.subst p).and ((inc_def W.ord_def (b.width.comp p) q).and t)).of_eq ?_
  exact fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.live,h.order,h.atom⟩⟩

theorem Internal.below (b : B.Internal M) (W : Ledger M d (r+1))
    (p : Fn M z) (q : Fn M v) (e : Fn M l) : Ad M (fun i => B.Below W (z i) (v i) (l i)) := by
  unfold Below
  exact M.all fun g x =>
    (x.lt (b.width.comp (p.comp g))).imp (W.ord_def ((q.comp g).idx x) (e.comp g))

def Live (B : Board N r) (W : Ledger M d (r+1)) (z l : N) :=
  ∃ v, B.Draw W z v ∧ B.Below W z v l

theorem Internal.live (b : B.Internal M) (W : Ledger M d (r+1))
    (p : Fn M z) (e : Fn M l) : Ad M (fun i => B.Live W (z i) (l i)) := by
  unfold Live
  exact M.ex fun g x => (b.draw W (p.comp g) x).and (b.below W (p.comp g) x (e.comp g))

theorem Live.fire {z t l : N} (q : B.Live W z l) (laws : B.Rules M d step)
    (p : B.Fire M d z t) : B.Live W t l := by
  obtain ⟨v,d,h⟩ := q
  exact d.fire laws p h

theorem Live.drop {z t l : N} (q : B.Live W z l)
    (p : B.Drop z t) : ∃ a, W.L a l ∧ B.Live W t a := by
  obtain ⟨v,d,h⟩ := q
  obtain ⟨m,w,e⟩ := p
  refine ⟨_,h _ w,v,⟨m,fun _ _ a b => d.order a (b.trans w),?_⟩,?_⟩
  · exact fun _ _ _ _ k => d.atom (e _ _ _ _ k)
  exact fun i l => d.order l w

theorem Live.round {z t l : N} (q : B.Live W z l) (laws : B.Rules M d step)
    (b : B.Internal M) (p : step z t) : ∃ a, W.L a l ∧ B.Live W t a := by
  by_contra bad
  have test : Ad M (fun h => ∀ z, B.Live W z l → ¬B.work z t h) :=
    M.all fun h z => (b.live W z (M.K l)).imp (b.work z (M.K t) h).neg
  have none := M.ind test (by
      intro i a w
      exact bad (a.drop (laws.done i t a.choose_spec.1.live w))) (by
      intro h ih i a w
      obtain ⟨j,g,m⟩ := laws.advance i t h a.choose_spec.1.live w
      exact ih j (a.fire laws g) m)
  obtain ⟨h,e⟩ := laws.beginRun z t q.choose_spec.1.live p
  exact none h z q e

#print axioms Live.round
end Board

end OneY.PairPTO.ACA.Geo.Mixed
