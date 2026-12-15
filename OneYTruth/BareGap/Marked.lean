import OneYTruth.BareGap.LogicalLaws
import OneYTruth.Gap.CompTicket

/-! Cut a marked site using the same reindexing for public and private prices. -/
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
theorem copied (s : w.Site c) (e : (Grade.top i).Paid (cap D+4) c w.b) :
    ∃ u f, World.Copy T.B.W w u f c i (high 0 _) ∧ Flow w u f (.top i) := by
  obtain ⟨u,f,h,q,b,v,l⟩ := cut T.pos s e
  refine ⟨_,_,⟨⟨h.toEmbed,q,b.le.trans e.lt.le⟩,b,v.future,l,?_⟩,h⟩
  intro j t x hx _ lt r
  rcases lt with lt|⟨_,lt⟩
  · exact h.ends (.top j) lt trivial _ hx r
  exact (lt.ne (key_eq _ _)).elim

structure Mark (T : Kit D r m) (w : T.State) (c : (Dot (r+1) m)) (p : F 0 r 3) :
    Prop extends World.Site w c where
  edge : (Grade.top (guard p)).Paid (cap D+4) c w.b
  size : p.shape.depth ≤ D

theorem mark (a : Flow w u f (.top i)) (l : cap D ≤ i) (m : T.Mark w c p) :
    T.Mark u (f c) p := by
  have sz := m.size
  have b : guard p < i := by unfold guard; unfold cap at l; omega
  exact ⟨a.sites _ m.toSite m.edge.lt,a.ends (.top (guard p)) b trivial _ m.mem m.edge,sz⟩

theorem routeMark (a : T.Route w u f) (m : T.Mark w c p) : T.Mark u (f c) p :=
  mark a (Nat.le_succ _) m

variable [WellFoundedLT (Dot (r+1) m)]
theorem mark_new (pay : T.data.pay (n+1) w) (sz : p.shape.depth ≤ D) :
    ∃ u f x, Spawn w u f (cap D+1) n x ∧ T.Mark u x p := by
  obtain ⟨u,f,x,a⟩ := spawn T.pos (Nat.succ_pos (cap D)) pay
  have b : guard p < cap D + 1 - 1 := by unfold guard cap; omega
  exact ⟨_,_,_,a,World.ordinal a.new,⟨b.trans a.edge.1,a.edge.2.less b.le⟩,sz⟩

omit [WellFoundedLT (Dot (r+1) m)] in
theorem live_reg (s : w.Site c) (ok : Ready w c v) (p : F 0 r 3) (i) :
    (registered c p i v).live w w.b :=
  ⟨s,w.below _ s.mem,fun j => ok .set j,fun j => ok .ord j⟩

omit [WellFoundedLT (Dot (r+1) m)] in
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

omit [WellFoundedLT (Dot (r+1) m)] in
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
  have high : cap D ≤ cap D+1 := by omega
  have ok := widen (a.write (s:=.num) (z:=n) trivial i) m.edge.lt.le
  have live := live_reg m.toSite a p i
  apply create e high true (.member n (registered c p i v)) (Nat.zero_le _)
  · intro u f x s
    exact Real.live_map s.toEmbed live le_rfl (fun z hz _ => s.after _ hz.mem)
  · exact fun _ _ _ => ⟨trivial,fun _ => trivial⟩
  · intro u f b _
    have t := (push b high).has ok (p:=p) (d:=true) h
    exact ⟨(mark b high m).edge,t⟩
  · intro u f b _ val
    exact (all b k high).send val


end Kit

end OmegaY.PTO.Gap.Comp.Plane
