import OneYTruth.BareGap.Over

/-! Recover an instance from a positive membership claim. -/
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
variable [WellFoundedLT (Dot (r+1) m)]
theorem unpack (m : T.Mark w c p) (a : Ready w c v)
    (h : T.Holds w true (.member n (registered c p i v)))
    (k : T.Holds w false (label .outer (put v .num i n) p)) : T.Win w := by
  have prior := a.write (s:=.num) (z:=n) trivial i
  obtain ⟨z,f,first,d₁⟩ := copied m.toSite m.edge
  have k' := form d₁ (widen prior m.edge.lt.le) k
    (public_lt w false _ _)
  have fix₁ := fixed prior first.fixed
  rw [fix₁] at k'
  have ok := first.body.toEmbed.ready prior
  rw [fix₁] at ok
  obtain ⟨u,left,b,embed⟩ := World.overlay first m.toSite
  have mark : (Grade.top (guard p)).Paid (cap D+4) c u.b := by rw [b]; exact m.edge
  have site : u.Site c := left.site m.toSite
  obtain ⟨s,g,second,d₂⟩ := copied site mark
  obtain ⟨x,sx,live,_,y,d,hg⟩ := h.2.2.2 trivial
  cases d with
  | atom =>
    have less : c < x := live.2.1
    have here : u.Site x := left.site sx
    obtain ⟨t,l,e,eq⟩ := World.restrict T.B.W (second.site here)
    have step := hg.transport sx (w.below _ sx.mem) (Rich.of_id left.toEmbed)
    rw [Tag.ident] at step
    have evidence := good_iff.mp (step.transport here (u.below _ here.mem) d₂.toRich) t id (View.of_id l eq)
    rw [Tag.ident] at evidence
    change (Grade.top (guard p)).Paid (cap D+4) (g c) t.b ∧
      T.Holds t true (label .outer (Store.map g (put v .num i n)) p) at evidence
    have kept := fixed prior (f:=g) (fun z p d => second.fixed z (left.point p) d)
    rw [kept] at evidence
    have old := bridge embed first.endpoint second d₂ site ok here less l evidence.1 k'
    apply left.raise
    apply second.toRebase.raise
    rw [e]
    exact (show Answer T.P t.b t.tickets from old.send evidence.2).raise
      (l.bound.trans (s.below _ (second.site here).mem).le)


end Kit

end OmegaY.PTO.Gap.Comp.Plane
