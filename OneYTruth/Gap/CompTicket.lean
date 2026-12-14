import OneYTruth.Gap.CompTransfer

/-! The two copies used for comprehension. The first copy of the
continuation is frozen during the second cut. The second ticket, at
a site beyond its corresponding moved register, is consumed only in
that ticket's own future prefix. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OmegaY.Keys
variable {K r m D n i j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f g : X → X}
  {p : F K r m} {d : Bool} {v : Store K r m X}

def registered (c : X) (p : F K r m) (i : ℕ) (v : Store K r m X) :=
  Real.registered c p i v.num v.real v.ord

omit [LinearOrder X] in
theorem reg_move (c : X) (p : F K r m) (i : ℕ) (v : Store K r m X) (f : X → X) :
    (registered c p i v).rename f = registered (f c) p i (Store.map f v) := rfl

theorem reg_live (s : w.Site c) (ok : Ready w c v) (p : F K r m) (i) :
    (registered c p i v).live w w.b :=
  ⟨s,w.below _ s.mem,fun j => ok .set j,fun j => ok .ord j⟩

theorem Ready.widen (a : Ready w c v) (h : c ≤ x) : Ready w x v := by
  intro s i
  have z := a s i
  cases s with
  | num => trivial
  | ord => exact ⟨z.1,z.2.trans_le h⟩
  | set =>
    change (v.real i).live w c at z
    change (v.real i).live w x
    cases eq : v.real i with
    | outside => trivial
    | registered =>
      rw [eq] at z
      exact ⟨z.1,z.2.1.trans_le h,z.2.2⟩

theorem Ready.fixed (a : Ready w c v) (l : ∀ y ∈ w.points, y < c → f y = y) :
    Store.map f v = v := by
  have names : Real.rename f ∘ v.real = v.real := funext fun j =>
    Real.fixed (a .set j) (fun _ h => l _ h.mem)
  have ords : f ∘ v.ord = v.ord := funext fun j =>
    l _ (World.ordinal (a .ord j).1).mem (a .ord j).2
  simp only [Store.map,ren,Ren.act,names,ords]

namespace Setup
variable [WellFoundedLT X]

theorem pack (e : T.data.pay 1 w) (m : T.Mark w c p) (a : Ready w c v)
    (k : T.Holds w false (.member n (registered c p i v)))
    (h : T.Holds w true (label .outer (put v .num i n) p)) : T.Win w := by
  have high : r+2 ≤ r+4 := by omega
  have ok := (a.write (s:=.num) (z:=n) trivial i).widen m.edge.lt.le
  have live := reg_live m.toSite a p i
  apply create e high true (.member n (registered c p i v))
  · intro u f x s
    exact Real.live_map s.toEmbed live le_rfl (fun z hz _ => s.after _ hz.mem)
  · intro u f b _
    have t := (b.push high).has ok (p:=p) (d:=true) h
    exact ⟨(b.mark high m).edge,t⟩
  · intro u f b _ val
    exact (b.all k high).send val (T.fixed_lt _ (show tick true < tick false by decide))

/-- A continuation sent below the register price survives a second cut
at that same register, where it is transferred to the copied register. -/
theorem bridge {z y : T.State}
    (b : World.Embed T.W z z.b w id) (eq : z.b = c)
    (a : World.Copy T.W w u f c (ofLex (T.guard p)).1 (ofLex (T.guard p)).2)
    (s' : w.Site c) (ok : Ready z z.b v)
    (o : w.Site x) (prior : c < x) (l : World.Future T.W u (f x) y id)
    (charge : T.Edge (T.guard p) (f c) y.b)
    (k : T.Holds z false (label .outer v p)) :
    T.Holds y false (label .outer v p) := by
  have included (i) (h : i ∈ z.points) : i ∈ w.points :=
    b.points _ (by rwa [World.below_iff])
  have fix (i) (h : i ∈ z.points) := a.fixed i (included _ h) ((z.below i h).trans_eq eq)
  have old (i) (h : i ∈ z.points) : f i < f x :=
    a.less (included i h) o.mem (w.below _ o.mem) (((z.below i h).trans_eq eq).trans prior)
  have base := (b.follow a.toEmbed).chain l.toEmbed old
  have same : (label .outer v p).map (id ∘ f ∘ id) = label .outer v p := by
    have e := WorldCopy_form (p:=p) base ok
    rw [ok.fixed (f:=id ∘ f ∘ id) (fun _ m _ => fix _ m)] at e
    exact e.symm
  have t := k.map base
  rw [same] at t
  apply t
  intro d s edge key
  have key' : Allocation.Supported (ofLex (T.charge z false (label .outer v p))).2
      (w.low w.b) := by
    rw [World.below_iff]
    exact Allocation.Supported.mono key (fun _ => included _)
  have rk := a.inner _ _ d c (by rw [World.below_iff]; exact included _ s.mem)
    (by rw [World.below_iff]; exact s'.mem) key' (by rw [← eq]; exact edge)
  have pr : relabel f (T.charge z false (label .outer v p)) =
      T.charge z false (label .outer v p) := by
    unfold relabel
    rw [stay key fix]
    rfl
  have first : T.Edge (relabel f (T.charge z false (label .outer v p))) (f d) (f c) := rk
  change T.Edge (relabel f _) (f d) _
  rw [pr] at first ⊢
  exact first.later (charge.less (T.public_lt z _ _ _) (fit_later first.fit first.lt.le))

theorem unpack (m : T.Mark w c p) (a : Ready w c v)
    (h : T.Holds w true (.member n (registered c p i v)))
    (k : T.Holds w false (label .outer (put v .num i n) p)) : T.Win w := by
  have prior := a.write (s:=.num) (z:=n) trivial i
  obtain ⟨z,f,first⟩ := World.copy T.W m.toSite m.edge
  have k' := (copy_flow (T.guard p) first).form (prior.widen m.edge.lt.le) k
    (T.public_lt w false _ _)
  have fix₁ := prior.fixed first.fixed
  rw [fix₁] at k'
  have ok := first.body.toEmbed.ready prior
  rw [fix₁] at ok
  obtain ⟨u,left,b,embed⟩ := World.overlay first m.toSite
  have mark : T.Edge (T.guard p) c u.b := by rw [b]; exact m.edge
  have site : u.Site c := left.site m.toSite
  obtain ⟨s,g,second⟩ := World.copy T.W site mark
  obtain ⟨x,sx,live,_,_,y,d,hg⟩ := h
  cases d with
  | atom =>
    have less : c < x := live.2.1
    have here : u.Site x := left.site sx
    obtain ⟨t,l,e,_⟩ := World.restrict T.W (second.site here)
    have step := hg.transport sx (w.below _ sx.mem) left.toEmbed
    rw [Tag.ident] at step
    have evidence := good_iff.mp (step.transport here (u.below _ here.mem) second.toEmbed) t id l
    rw [Tag.ident] at evidence
    change T.Edge (T.guard p) (g c) t.b ∧
      T.Holds t true (label .outer (Store.map g (put v .num i n)) p) at evidence
    have fixed := prior.fixed (f:=g) (fun z p d => second.fixed z (left.point p) d)
    rw [fixed] at evidence
    have old := bridge embed first.endpoint second site ok here less l evidence.1 k'
    apply left.raise
    apply second.toRebase.raise
    unfold Win at *
    rw [e]
    exact (show Answer T.P t.b t.tickets from old.ordinary evidence.2).raise
      (l.bound.trans (s.below _ (second.site here).mem).le)

#print axioms unpack
end Setup
end OmegaY.PTO.Gap.Comp
