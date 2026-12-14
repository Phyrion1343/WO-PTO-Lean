import OneYTruth.Gap.CompCompre

/-! Boundedness uses one common marker, allocated before the numerical
challenge. The continuation of the bounded existential stays in place
while the unbounded witness and positive evidence are copied below it. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f : X → X}
  {p : F K r m} {v : Store K r m X} {s : Kind}

theorem name (a : x ∈ w.ord) : Live w w.b .ord (K:=K) (r:=r) (m:=m) x :=
  ⟨a,w.below _ (World.ordinal a).mem⟩

theorem existsPrior (o : c ∈ w.ord) (a : T.Route w u f) : f c ∈ u.ord :=
  a.ord _ o (w.below _ (World.ordinal o).mem)

omit [LinearOrder X] in
theorem ignore_y (free : ¬p.free .ord j) (v : Store K r m X) (i : ℕ) (x c : X) :
    Agree p (put (put v .ord j c) .ord i x) (put v .ord i x) :=
  Agree.write (i:=i) (s:=.ord) (unchanged (p:=.all .ord i p) (fun h => free h.2) c) x

variable [WellFoundedLT X]

theorem Loss.give (a : T.Loss (n+4) w) (ok : Ready w w.b v)
    (h : T.data.has w false v (F.ex s i p)) {y : Arg (Real K r m X) X s}
    (b : Live w w.b s y) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      T.data.has u false (Store.map f (put v s i y)) p := by
  obtain ⟨u,f,r,l,t⟩ := a.witness ok h b
  obtain ⟨z,g,d,o,k⟩ := l.neg (r.ready (ok.write b i)) t
  rw [Store.compose] at k
  exact ⟨z,_,routeTrans r d,o,k⟩

theorem Loss.take (a : T.Loss (n+4) w) (ok : Ready w w.b v)
    (h : T.data.has w true v (F.ex s i p)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ ∃ y, Live u u.b s y ∧
      T.data.has u true (put (Store.map f v) s i y) p := by
  obtain ⟨u,f,r,l,t⟩ := a.neg (p:=.all s i p.neg) ok h
  obtain ⟨z,g,d,o,y,b,k⟩ := l.opened (p:=.all s i p.neg) (r.ready ok) trivial t
  rw [Store.compose] at k
  have rd := routeTrans r d
  obtain ⟨_,h,e,q,m⟩ := o.opened (p:=p.neg) ((rd.ready ok).write b i) trivial k
  rw [Store.write,Store.compose] at m
  exact ⟨_,_,routeTrans rd e,q,_,routeName e b,m.1⟩

abbrev boundedEx (i j : ℕ) (p : F K r m) : F K r m :=
  F.ex .ord i ((F.atom (.below i j)).both p)

theorem smallWitness (l : T.Loss 9 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v) (o : c ∈ w.ord) (a : x ∈ w.ord) (lt : x < c)
    (k : T.data.has w false (put v .ord j c) (boundedEx i j p))
    (h : T.data.has w true (put v .ord i x) p) : False := by
  have b := ok.write (s:=.ord) (z:=c) (name o) j
  have b' := b.write (s:=.ord) (z:=x) (name a) i
  obtain ⟨u,f,r,y,t⟩ := l.give (s:=.ord) (y:=x) b k (name a)
  obtain ⟨z,g,e,q,d|d⟩ := y.both (r.ready b') t
  · have low : (put (put v .ord j c) .ord i x).ord i < (put (put v .ord j c) .ord i x).ord j := by
      simpa [put,ne.symm]
    rw [Store.compose] at d
    have fwd := (routeOrder (routeTrans r e) b' i j).1.mpr low
    apply q.loss
    apply unit (startFinite q.pay 1)
    exact (Tag.bit_eq _ fwd) ▸ (show T.Holds z false (.bit _) from d)
  · have val : T.data.has w true (put (put v .ord j c) .ord i x) p :=
      Holds.cast h ((ignore_y free v i x c).symm.label _)
    exact q.loss (Holds.ordinary d (routeVal e (r.ready b') (routeVal r b' val)))

theorem cutWitness (l : T.Loss 9 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord) (a : x ∈ w.ord)
    (k : T.data.has w false (put v .ord j c) (boundedEx i j p))
    (h : T.data.has w true (put v .ord i x) p) : False := by
  have b := ok.widen m.edge.lt.le
  obtain ⟨u,f,e,eq,r,g,fixed,lt,val⟩ := copy_public m
    (b.write (s:=.ord) (z:=x) (name a) i) h
  have y : T.Loss 9 u := by
    obtain ⟨z,a,d⟩ := l.pay
    exact ⟨⟨z,e.site a,by rw [eq]; exact d⟩,fun h => l.loss (e.raise h)⟩
  have t := r.ready b
  have t' := routeVal r (b.write (s:=.ord) (z:=c) (name o) j) k
  rw [Store.ident] at t t'
  rw [Store.write,ok.fixed fixed] at val
  exact smallWitness y ne free t (existsPrior o r) (g.ord _ a (w.below _ (World.ordinal a).mem))
    (lt _ (World.ordinal a).mem) t' val

theorem boundInstance (l : T.Loss 15 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord)
    (h : T.data.has w true v (.all .num k (.ex .ord i p)))
    (t : T.data.has w false (put v .ord j c) (.all .num k (boundedEx i j p))) : False := by
  have b := ok.widen m.edge.lt.le
  obtain ⟨u,f,r,y,n,_,q⟩ := l.opened (p:=.all .num k (boundedEx i j p)) (b.write (s:=.ord) (z:=c) (name o) j) trivial t
  obtain ⟨z,g,e,d,a⟩ := y.inst (y:=n) (r.ready b) (routeVal r b h) trivial
  obtain ⟨_,s,t,l,x,live,val⟩ := d.take (e.ready ((r.ready b).write (s:=.num) (z:=n) trivial k)) a
  have path := routeTrans (routeTrans r e) t
  rw [Store.write] at q
  have q' := routeVal t (e.ready (((r.ready b).write (s:=.ord) (z:=f c)
    (name (existsPrior o r)) j).write (s:=.num) (z:=n) trivial k)) (routeVal e
      (((r.ready b).write (s:=.ord) (z:=f c) (name (existsPrior o r)) j).write
        (s:=.num) (z:=n) trivial k) q)
  have prior := (routePrior path m.toSite ok).write (s:=.num) (z:=n) trivial k
  rw [Store.compose,Store.write,Store.compose] at val
  simp only [Store.write,Store.compose,next,id_eq] at q'
  exact cutWitness l ne free (routeMark path m) prior (existsPrior o path) live.1 q' val

theorem bounded (T : Setup K r m D X) (k i j) (p : F K r m) (ne : i ≠ j) (free : ¬p.free .ord j) :
    T.data.supplies (F.bound k i j p) := by
  refine ⟨21,?_⟩
  intro w v pay ok h
  by_contra no
  have l : T.Loss 21 w := ⟨pay,no⟩
  obtain ⟨u,f,b,y,a⟩ := l.opened (p:=F.bound k i j p) ok trivial h
  obtain ⟨z,g,c,s0,m⟩ := mark_new y.pay p
  apply y.loss
  apply s0.raise
  by_contra nod
  have d : T.Loss 19 z := ⟨s0.pay,nod⟩
  have prior := s0.prior (b.ready ok)
  have uok := s0.toEmbed.ready (b.ready ok)
  have e := s0.push (show r+2 ≤ r+4 by omega)
  obtain ⟨t,s,q,x,val⟩ := d.give (s:=.ord) (i:=j) (y:=c)
    (p:=.all .num k (boundedEx i j p)) uok (e.has (b.ready ok) a.2) (name s0.new)
  rw [Store.write] at val
  exact boundInstance x ne free (routeMark q m) (routePrior q m.toSite prior)
    (existsPrior s0.new q) (routeVal q uok (e.has (b.ready ok) a.1)) val

#print axioms bounded
end OmegaY.PTO.Gap.Comp.Setup
