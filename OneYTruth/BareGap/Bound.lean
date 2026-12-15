import OneYTruth.BareGap.Public

/-! One ordinal bound works for all numerical challenges. -/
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
theorem name (a : x ∈ w.ord) : Live w w.b .ord (K:=0) (r:=r) (m:=3) x :=
  ⟨a,w.below _ (World.ordinal a).mem⟩

theorem existsPrior (o : c ∈ w.ord) (a : T.Route w u f) : f c ∈ u.ord :=
  a.ord _ o (w.below _ (World.ordinal o).mem)

theorem ignore_y (free : ¬p.free .ord j) (v : Store 0 r 3 (Dot (r+1) m)) (i : ℕ) (x c : (Dot (r+1) m)) :
    Agree p (put (put v .ord j c) .ord i x) (put v .ord i x) :=
  Agree.write (i:=i) (s:=.ord) (unchanged (p:=.all .ord i p) (fun h => free h.2) c) x

variable [WellFoundedLT (Dot (r+1) m)]

theorem Loss.give (a : T.Loss (n+4) w) (ok : Ready w w.b v)
    (h : T.data.has w false v (F.ex s i p)) {y : Arg (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) s}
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

abbrev boundedEx (i j : ℕ) (p : F 0 r 3) : F 0 r 3 :=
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
    exact q.loss (Holds.send d (routeVal e (r.ready b') (routeVal r b' val)))

theorem cutWitness (l : T.Loss 9 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord) (a : x ∈ w.ord)
    (k : T.data.has w false (put v .ord j c) (boundedEx i j p))
    (h : T.data.has w true (put v .ord i x) p) : False := by
  have b := widen ok m.edge.lt.le
  obtain ⟨u,f,e,eq,r,g,fixed,lt,val⟩ := copy_public m
    (b.write (s:=.ord) (z:=x) (name a) i) h
  have y : T.Loss 9 u := by
    exact ⟨Budget.change l.pay e.toEmbed eq,fun h => l.loss (e.raise h)⟩
  have t := r.ready b
  have t' := routeVal r (b.write (s:=.ord) (z:=c) (name o) j) k
  rw [Store.ident] at t t'
  rw [Store.write,Kit.fixed ok fixed] at val
  exact smallWitness y ne free t (existsPrior o r) (g.ord _ a (w.below _ (World.ordinal a).mem))
    (lt _ (World.ordinal a).mem) t' val

theorem boundInstance (l : T.Loss 15 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord)
    (h : T.data.has w true v (.all .num k (.ex .ord i p)))
    (t : T.data.has w false (put v .ord j c) (.all .num k (boundedEx i j p))) : False := by
  have b := widen ok m.edge.lt.le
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

theorem bounded (T : Kit D r m) (k i j) (p : F 0 r 3) (ne : i ≠ j) (free : ¬p.free .ord j) :
    T.data.supplies (F.bound k i j p) := by
  refine ⟨21,?_⟩
  intro w v pay ok h
  by_contra no
  have l : T.Loss 21 w := ⟨pay,no⟩
  obtain ⟨u,f,b,y,a⟩ := l.opened (p:=F.bound k i j p) ok trivial h
  have lim := height h
  have sz : p.shape.depth ≤ D := by
    simp only [F.bound,F.ex,F.neg,F.both,F.bot,F.shape,Prices.Form.depth] at lim
    omega
  obtain ⟨z,g,c,s0,m⟩ := mark_new (p:=p) y.pay sz
  apply y.loss
  apply raised s0
  by_contra nod
  have d : T.Loss 19 z := ⟨s0.pay,nod⟩
  have prior := prior s0 (b.ready ok)
  have uok := s0.toEmbed.ready (b.ready ok)
  have e := push s0.toFlow (Nat.le_succ _)
  obtain ⟨t,s,q,x,val⟩ := d.give (s:=.ord) (i:=j) (y:=c)
    (p:=.all .num k (boundedEx i j p)) uok (e.has (b.ready ok) a.2) (name s0.new)
  rw [Store.write] at val
  exact boundInstance x ne free (routeMark q m) (routePrior q m.toSite prior)
    (existsPrior s0.new q) (routeVal q uok (e.has (b.ready ok) a.1)) val


end Kit

end OmegaY.PTO.Gap.Comp.Plane
