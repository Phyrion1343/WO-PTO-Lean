import OneYTruth.BareGap.Machine
import OneYTruth.Gap.CompTicket

/-! Both directions of the register semantics. For the second direction
the copy at the guard is retained before copying the positive record. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}
variable {p q : F 0 0 0} {v v' : Store 0 0 0 X} {d : Bool} {t t' : Tag 0 0 0 X}

structure Mark (T : Stage D X) (w : T.State) (c : X) (p : F 0 0 0) :
    Prop extends World.Site w c where
  edge : T.Edge (guard p) c w.b
  size : p.shape.depth ≤ D

theorem Flow.mark (a : T.Flow w u f i) (l : top D ≤ i) (m : T.Mark w c p) :
    T.Mark u (f c) p := by
  have sz := m.size
  have b : guard p < i := by unfold guard; unfold top at l; omega
  exact ⟨a.sites _ m.toSite m.edge.lt,a.ends _ b _ m.toSite m.edge,sz⟩

theorem routeMark (a : T.Route w u f) (m : T.Mark w c p) : T.Mark u (f c) p :=
  a.mark (Nat.le_succ _) m

variable [WellFoundedLT X]
theorem mark_new (pay : T.data.pay (n+1) w) (sz : p.shape.depth ≤ D) :
    ∃ u f x, T.Spawn w u f (top D+1) n x ∧ T.Mark u x p := by
  obtain ⟨u,f,x,a⟩ := spawn (Nat.succ_pos (top D)) pay
  have b : guard p < top D + 1 - 1 := by unfold guard top; omega
  exact ⟨_,_,_,a,World.ordinal a.new,a.edge.less b,sz⟩

omit [WellFoundedLT X] in
theorem live_reg (s : w.Site c) (ok : Ready w c v) (p : F 0 0 0) (i) :
    (registered c p i v).live w w.b :=
  ⟨s,w.below _ s.mem,fun j => ok .set j,fun j => ok .ord j⟩

omit [WellFoundedLT X] in
theorem widen (a : Ready w c v) (h : c ≤ x) : Ready w x v := by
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

omit [WellFoundedLT X] in
theorem fixed (a : Ready w c v) (l : ∀ y ∈ w.points, y < c → f y = y) :
    Store.map f v = v := by
  have names : Real.rename f ∘ v.real = v.real := funext fun j =>
    Real.fixed (a .set j) (fun _ h => l _ h.mem)
  have ords : f ∘ v.ord = v.ord := funext fun j =>
    l _ (World.ordinal (a .ord j).1).mem (a .ord j).2
  simp only [Store.map,ren,Ren.act,names,ords]

theorem pack (e : T.data.pay 1 w) (m : T.Mark w c p) (a : Ready w c v)
    (k : T.Holds w false (.member n (registered c p i v)))
    (h : T.Holds w true (label .outer (put v .num i n) p)) : T.Win w := by
  have high : top D ≤ top D+1 := by omega
  have ok := widen (a.write (s:=.num) (z:=n) trivial i) m.edge.lt.le
  have live := live_reg m.toSite a p i
  apply create e high true (.member n (registered c p i v)) (Nat.zero_le _)
  · intro u f x s
    exact Real.live_map s.toEmbed live le_rfl (fun z hz _ => s.after _ hz.mem)
  · intro u f b _
    have t := (b.push high).has ok (p:=p) (d:=true) h
    exact ⟨(b.mark high m).edge,t⟩
  · intro u f b _ val
    exact (b.all k high).send val cheaper

/-- A continuation sent below the register price survives a second cut
at that same register, where it is transferred to the copied register. -/
theorem bridge {z y : T.State}
    (b : World.Embed T.W z z.b w id) (eq : z.b = c)
    (a : World.Copy T.W w u f c (guard p) (high 0 X))
    (s' : w.Site c) (ok : Ready z z.b v)
    (o : w.Site x) (prior : c < x) (l : World.Future T.W u (f x) y id)
    (charge : T.Edge (guard p) (f c) y.b)
    (k : T.Holds z false (label .outer v p)) :
    T.Holds y false (label .outer v p) := by
  have included (i) (h : i ∈ z.points) : i ∈ w.points :=
    b.points _ (by rwa [World.below_iff])
  have fix (i) (h : i ∈ z.points) := a.fixed i (included _ h) ((z.below i h).trans_eq eq)
  have old (i) (h : i ∈ z.points) : f i < f x :=
    a.less (included i h) o.mem (w.below _ o.mem) (((z.below i h).trans_eq eq).trans prior)
  have base := (b.follow a.toEmbed).chain l.toEmbed old
  have same : (label .outer v p).map (id ∘ f ∘ id) = label .outer v p := by
    have e := base.label (M:=.outer) trivial ok p
    rw [fixed ok (f:=id ∘ f ∘ id) (fun _ m _ => fix _ m)] at e
    exact e.symm
  have t := k.map base
  rw [same] at t
  apply t
  intro d s edge
  have rk := a.inner _ _ d c (by rw [World.below_iff]; exact included _ s.mem)
    (by rw [World.below_iff]; exact s'.mem) (support _)
    (show T.Edge (fee false (label .outer v p)) d c by rw [← eq]; exact edge)
  rw [high_move] at rk
  exact Edge.later rk (charge.less (public_lt _ _ _))

theorem unpack (m : T.Mark w c p) (a : Ready w c v)
    (h : T.Holds w true (.member n (registered c p i v)))
    (k : T.Holds w false (label .outer (put v .num i n) p)) : T.Win w := by
  have prior := a.write (s:=.num) (z:=n) trivial i
  obtain ⟨z,f,first⟩ := World.copy T.W m.toSite m.edge
  have k' := (copy_flow first).form (widen prior m.edge.lt.le) k
    (public_lt false _ _)
  have fix₁ := fixed prior first.fixed
  rw [fix₁] at k'
  have ok := first.body.toEmbed.ready prior
  rw [fix₁] at ok
  obtain ⟨u,left,b,embed⟩ := World.overlay first m.toSite
  have mark : T.Edge (guard p) c u.b := by rw [b]; exact m.edge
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
    change T.Edge (guard p) (g c) t.b ∧
      T.Holds t true (label .outer (Store.map g (put v .num i n)) p) at evidence
    have kept := fixed prior (f:=g) (fun z p d => second.fixed z (left.point p) d)
    rw [kept] at evidence
    have old := bridge embed first.endpoint second site ok here less l evidence.1 k'
    apply left.raise
    apply second.toRebase.raise
    rw [e]
    exact (show Answer T.P t.b t.tickets from old.send evidence.2 cheaper).raise
      (l.bound.trans (s.below _ (second.site here).mem).le)

#print axioms unpack
end Stage
end OmegaY.PTO.Gap.Comp.Static
