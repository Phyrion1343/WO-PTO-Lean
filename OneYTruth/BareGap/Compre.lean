import OneYTruth.BareGap.Unpack
import OneYTruth.Gap.CompCompre

/-! Comprehension for arbitrary formulas of bounded derivation depth. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
variable {s : Kind}
theorem routeTrans (a : T.Route w u f) (b : T.Route u z g) : T.Route w z (g ∘ f) :=
  a.thenTop b

theorem routePrior (a : T.Route w u f) (s : w.Site c) (l : Ready w c v) :
    Ready u (f c) (Store.map f v) := by
  intro i j
  have m := a.live (w.below _ s.mem).le
    (fun y hy => a.toEmbed.less hy.mem s.mem (w.below _ s.mem)) (l i j)
  cases i <;> exact m

theorem routeName (a : T.Route w u f) {y : Arg (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) s}
    (l : Live w w.b s y) : Live u u.b s (next f s y) :=
  a.live le_rfl (fun _ h lt => u.below _ (a.sites _ h lt).mem) l

variable [WellFoundedLT (Dot (r+1) m)]
structure Loss (T : Kit D r m) (n : ℕ) (w : T.State) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

namespace Loss

theorem lower (a : T.Loss n w) (l : j ≤ n) : T.Loss j w :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem build (a : T.Loss (n+1) w) (ok : Ready w w.b v) (d) (p : F 0 r 3)
    (call : Callable d p) (sz : p.shape.depth ≤ D)
    (code : ∀ u f, T.Route w u f → T.Loss n u →
      T.data.demand u d (Store.map f v) p → T.Win u) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u d (Store.map f v) p := by
  by_contra h
  apply a.loss
  apply allocate d p call sz a.pay (Nat.le_succ _) ok
  · intro u f b e demand
    exact Classical.byContradiction fun l => l (code u f b ⟨e,l⟩ demand)
  · intro u f b e val
    exact Classical.byContradiction fun l => h ⟨u,f,b,⟨e,l⟩,val⟩

theorem opened (a : T.Loss (n+1) w) (ok : Ready w w.b v) (call : Callable true p)
    (k : T.data.has w false v p) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.demand u true (Store.map f v) p := by
  by_contra h
  obtain ⟨u,f,b,l,v⟩ := a.build ok true p call (height k)
    (fun _ _ b l d => (h ⟨_,_,b,l,d⟩).elim)
  exact l.loss (T.rules.invoke (b.ready ok) (routeVal b ok k) v)

theorem arrow (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w true v (p.imp q)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u true (Store.map f v) q) := by
  by_contra no
  have sz := height h
  change max p.shape.depth q.shape.depth + 1 ≤ D at sz
  obtain ⟨u,f,b,l,y⟩ := a.build ok false p trivial (by omega) (by
    intro u f b l arg
    have r : T.data.has u true (Store.map f v) p := arg
    obtain ⟨t,g,d,z,k⟩ := l.build (b.ready ok) false q trivial (by omega) (by
      intro t g d z e
      change T.data.has t true (Store.map g (Store.map f v)) q at e
      rw [Store.compose] at e
      exact (no ⟨_,_,routeTrans b d,z,.inr e⟩).elim)
    exact z.loss (T.rules.invoke (d.ready (b.ready ok))
      (routeVal d (b.ready ok) (routeVal b ok h)) ⟨routeVal d (b.ready ok) r,k⟩) |>.elim)
  exact no ⟨u,f,b,l.lower (Nat.le_succ _),.inl y⟩

theorem inst (a : T.Loss (n+1) w) (ok : Ready w w.b v) (h : T.data.has w true v (.all s i p))
    {y : Arg (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) s} (l : Live w w.b s y) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i y)) p := by
  by_contra no
  obtain ⟨u,f,b,q,k⟩ := a.build (ok.write l i) false p trivial (by
    have a := height h; change p.shape.depth + 1 ≤ D at a; omega) (by
    intro u f b q val
    exact (no ⟨_,_,b,q,val⟩).elim)
  rw [Store.write] at k
  exact q.loss (T.rules.invoke (b.ready ok) (routeVal b ok h) ⟨_,routeName b l,k⟩)

theorem neg (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w true v p.neg) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u false (Store.map f v) p := by
  obtain ⟨u,f,b,l,e|e⟩ := a.arrow ok h
  · exact ⟨u,f,b,l,e⟩
  exact (l.loss (Holds.finish e)).elim

theorem both (a : T.Loss (n+5) w) (ok : Ready w w.b v) (h : T.data.has w false v (p.both q)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u false (Store.map f v) q) := by
  obtain ⟨u,f,b,l,e⟩ := a.opened (p:=p.both q) ok trivial h
  obtain ⟨t,g,d,y,k|k⟩ := l.arrow (b.ready ok) e.1
  · rw [Store.compose] at k
    exact ⟨_,_,routeTrans b d,y.lower (by omega),.inl k⟩
  obtain ⟨s,j,m,o,q⟩ := y.neg (d.ready (b.ready ok)) k
  rw [Store.compose,Store.compose] at q
  exact ⟨_,_,routeTrans (routeTrans b d) m,o,.inr q⟩

theorem witness (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w false v (F.ex s i p))
    {x : Arg (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) s} (m : Live w w.b s x) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i x)) p.neg := by
  obtain ⟨u,f,b,l,e⟩ := a.opened (p:=F.ex s i p) ok trivial h
  obtain ⟨t,g,d,y,k⟩ := l.inst (b.ready ok) e.1 (routeName b m)
  rw [← Store.write,Store.compose] at k
  exact ⟨_,_,routeTrans b d,y,k⟩

end Loss

omit [WellFoundedLT (Dot (r+1) m)] in
theorem row_ready (m : T.Mark w c p) (a : Ready w c v) (i j n) :
    Ready w w.b (row c p i j n v) :=
  ((widen a m.edge.lt.le).write (s:=.set) (z:=registered c p i v) (live_reg m.toSite a p i) j).write
    (s:=.num) (z:=n) trivial i

omit [WellFoundedLT (Dot (r+1) m)] in
theorem row_mem :
    label .outer (row c p i j n v) (.atom (.mem i j)) =
      Tag.member n (registered c p i v) := by
  simp [label,evalAtom,row,joined,put]

theorem comp_row (m : T.Mark w c p) (a : Ready w c v) (free : ¬p.free .set j)
    (h : T.Loss 7 w)
    (k : T.data.has w false (row c p i j n v) ((F.atom (.mem i j)).iff p)) : False := by
  have b := row_ready m a i j n
  obtain ⟨u,f,route,l,left|right⟩ := h.both b k
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp (.atom (.mem i j)) p) (route.ready b) trivial left
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply unpack key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.1
    exact Holds.cast y.2 ((row_eq _ i j n free).label _)
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp p (.atom (.mem i j))) (route.ready b) trivial right
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply pack o.pay key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.2
    exact Holds.cast y.1 ((row_eq _ i j n free).label _)

theorem comprehension (T : Kit D r m) (i j : ℕ) (p : F 0 r 3) (free : ¬p.free .set j) :
    T.data.supplies (F.compre i j p) := by
  refine ⟨13,?_⟩
  intro w v pay ok k
  have limit := height k
  have sz : p.shape.depth ≤ D := by
    simp only [F.compre,F.ex,F.neg,F.iff,F.both,F.bot,F.shape,Prices.Form.depth] at limit
    omega
  obtain ⟨u,f,c,s,m⟩ := mark_new pay sz
  apply raised s
  by_contra no
  have loss : T.Loss 12 u := ⟨s.pay,no⟩
  have a := prior s ok
  have b := s.toEmbed.ready ok
  have real : Live u u.b .set (registered c p i (Store.map f v)) := live_reg m.toSite a p i
  have l := (push s.toFlow (Nat.le_succ _)).has ok k
  obtain ⟨z,g,r,o,t⟩ := loss.witness (s:=.set) (i:=j)
    (p:=.all .num i ((F.atom (.mem i j)).iff p)) b l real
  have v' := b.write (s:=.set) real j
  obtain ⟨_,h,d,y,k'⟩ := o.neg (r.ready v') t
  obtain ⟨_,l,e,ls,n,_,n'⟩ := y.opened (p:=.all .num i ((F.atom (.mem i j)).iff p))
    (d.ready (r.ready v')) trivial k'
  have path := routeTrans (routeTrans r d) e
  refine comp_row (routeMark path m) (routePrior path m.toSite a) free ls (i:=i) (n:=n) ?_
  rw [← row_map]
  simp only [row,Store.write,Store.compose,next,id_eq,Real.comp] at n' ⊢
  exact n'


end Kit

end OmegaY.PTO.Gap.Comp.Plane
