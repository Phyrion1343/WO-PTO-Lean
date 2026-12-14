import OneYTruth.Gap.CompTicket

/-! At an endpoint with no available answer, installing a well-behaved
continuation reveals a nonwinning instance of its argument. These
eliminators combine the elementary allocation and invoke steps while
preserving the particular movement of physical names. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {c x : X} {f g : X → X}
  {p q : F K r m} {s : Kind} {d : Bool} {v : Store K r m X}

theorem routeTrans (a : T.Route w u f) (b : T.Route u z g) : T.Route w z (g ∘ f) := by
  refine ⟨a.toEmbed.follow b.toEmbed,?_⟩
  intro q lt y h e key
  have old (l) (m : l ∈ w.points) : f l ∈ u.points :=
    a.points _ (by rwa [World.below_iff])
  have l : relabel f q < T.ordBudget 0 := by
    apply Prices.earlier.mpr
    have eq := Prices.earlier.mp lt
    obtain ⟨v,he⟩ := Allocation.Supported.template key
    change Earlier _ (move f (ofLex q).2) _ _
    rw [← he,move_eval]
    rw [← he] at eq
    exact earlier_move (f:=fun i => (w.points.orderIsoOfFin rfl i).val)
      (fun i => a.le _ (by rw [World.below_iff]; exact (w.points.orderIsoOfFin rfl i).2)) v eq
  rw [← relabel_comp]
  exact b.ends _ l _ (a.sites _ h e.lt) (a.ends q lt _ h e key)
    (World.support_map key old)

theorem routePrior (a : T.Route w u f) (s : w.Site c) (l : Ready w c v) :
    Ready u (f c) (Store.map f v) := by
  intro i j
  have m := a.live (w.below _ s.mem).le
    (fun y hy => a.toEmbed.less hy.mem s.mem (w.below _ s.mem)) (l i j)
  cases i <;> exact m

theorem routeName (a : T.Route w u f) {y : Arg (Real K r m X) X s}
    (l : Live w w.b s y) : Live u u.b s (next f s y) :=
  a.live le_rfl (fun _ h lt => u.below _ (a.sites _ h lt).mem) l

variable [WellFoundedLT X]
structure Loss (T : Setup K r m D X) (n : ℕ) (w : T.State) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

namespace Loss

theorem lower (a : T.Loss n w) (l : j ≤ n) : T.Loss j w :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem build (a : T.Loss (n+1) w) (ok : Ready w w.b v) (d) (p : F K r m)
    (call : Callable d p)
    (code : ∀ u f, T.Route w u f → T.Loss n u →
      T.data.demand u d (Store.map f v) p → T.Win u) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u d (Store.map f v) p := by
  by_contra h
  apply a.loss
  apply T.lawOps.alloc d p call a.pay ok
  · intro u f b e demand
    exact Classical.byContradiction fun l => l (code u f b ⟨e,l⟩ demand)
  · intro u f b e val
    exact Classical.byContradiction fun l => h ⟨u,f,b,⟨e,l⟩,val⟩

theorem opened (a : T.Loss (n+1) w) (ok : Ready w w.b v) (call : Callable true p)
    (k : T.data.has w false v p) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.demand u true (Store.map f v) p := by
  by_contra h
  obtain ⟨u,f,b,l,v⟩ := a.build ok true p call
    (fun _ _ b l d => (h ⟨_,_,b,l,d⟩).elim)
  exact l.loss (T.rules.invoke (b.ready ok) (routeVal b ok k) v)

theorem arrow (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w true v (p.imp q)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u true (Store.map f v) q) := by
  by_contra no
  obtain ⟨u,f,b,l,y⟩ := a.build ok false p trivial (by
    intro u f b l arg
    have r : T.data.has u true (Store.map f v) p := arg
    obtain ⟨t,g,d,z,k⟩ := l.build (b.ready ok) false q trivial (by
      intro t g d z e
      change T.data.has t true (Store.map g (Store.map f v)) q at e
      rw [Store.compose] at e
      exact (no ⟨_,_,routeTrans b d,z,.inr e⟩).elim)
    exact z.loss (T.rules.invoke (d.ready (b.ready ok))
      (routeVal d (b.ready ok) (routeVal b ok h)) ⟨routeVal d (b.ready ok) r,k⟩) |>.elim)
  exact no ⟨u,f,b,l.lower (Nat.le_succ _),.inl y⟩

theorem inst (a : T.Loss (n+1) w) (ok : Ready w w.b v) (h : T.data.has w true v (.all s i p))
    {y : Arg (Real K r m X) X s} (l : Live w w.b s y) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i y)) p := by
  by_contra no
  obtain ⟨u,f,b,q,k⟩ := a.build (ok.write l i) false p trivial (by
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
    {x : Arg (Real K r m X) X s} (m : Live w w.b s x) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i x)) p.neg := by
  obtain ⟨u,f,b,l,e⟩ := a.opened (p:=F.ex s i p) ok trivial h
  obtain ⟨t,g,d,y,k⟩ := l.inst (b.ready ok) e.1 (routeName b m)
  rw [← Store.write,Store.compose] at k
  exact ⟨_,_,routeTrans b d,y,k⟩

end Loss
end OmegaY.PTO.Gap.Comp.Setup
