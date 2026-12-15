import OneYTruth.BareGap.Marked

/-! Insert an intermediate endpoint and then extend all lower prices past its guard. -/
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

theorem over (e : Rich w w.b u f) (d : (Grade.top j).Paid (cap D+4) c u.b)
    (low : ∀ x ∈ w.points, f x < c)
    (back : ∀ i : Fin r, ∀ x ∈ w.points, Line i.val (f x) (f x) c → Line i.val x x w.b)
    (up : ∀ i : Fin r, ∀ x ∈ w.points, Line i.val x x w.b → Line i.val (f x) (f x) c)
    (keep : ∀ p : Grade r m, p.Before (.top j) → p.In w.points →
      ∀ x ∈ w.points, p.Paid (cap D+4) x w.b → (p.move f).Paid (cap D+4) (f x) c) :
    Flow w u f (.top j) := by
  refine ⟨e,fun i _ h _ a => (up i _ h a).up (d.2.lower i.isLt),
    fun i _ h _ a => back i _ h (a.fromLeft (d.2.lower i.isLt) (low _ h).le (low _ h)),?_⟩
  intro p b s x h v
  apply (keep p b s x h v).crossTop d.2 _ T.pos
  cases p <;> exact b

variable [WellFoundedLT (Dot (r+1) m)]
theorem bridge {z y : T.State}
    (b : World.Embed T.B.W z z.b w id) (eq : z.b = c)
    (a : World.Copy T.B.W w u f c (guard p) (high 0 _))
    (e : Flow w u f (.top (guard p)))
    (s' : w.Site c) (ok : Ready z z.b v)
    (o : w.Site x) (prior : c < x) (l : World.Future T.B.W u (f x) y id)
    (charge : (Grade.top (guard p)).Paid (cap D+4) (f c) y.b)
    (k : T.Holds z false (label .outer v p)) :
    T.Holds y false (label .outer v p) := by
  have included : z.points ⊆ w.low w.b := fun i h =>
    by rw [World.below_iff]; exact b.points i (by rwa [World.below_iff])
  have fix (i) (h : i ∈ z.points) := a.fixed i (World.lower (included h)) ((z.below i h).trans_eq eq)
  have old (i) (h : i ∈ z.points) : f i < f x :=
    a.less (World.lower (included h)) o.mem (w.below _ o.mem) (((z.below i h).trans_eq eq).trans prior)
  have base := ((Rich.of_id b).follow e.toRich).chain (Rich.of_id l.toEmbed) old
  have cm : c ∈ w.low w.b := by rw [World.below_iff]; exact s'.mem
  have step : Flow z y (id ∘ f ∘ id) (.top (guard p)) := by
    apply over base charge
    · exact fun i h => a.less (World.lower (included h)) s'.mem (w.below _ s'.mem)
        ((z.below _ h).trans_eq eq)
    · intro i x h v
      rw [eq]
      exact e.back i.val _ (included h) _ cm v
    · intro i x h v
      rw [eq] at v
      exact e.line i.val _ (included h) _ (included h) _ cm v
    · intro q _ key x h v
      rw [eq] at v
      exact v.internal e.toRich (key.mono included) (included h) cm
  have val := form step ok k (public_lt _ _ _ _)
  rw [fixed ok (f:=id ∘ f ∘ id) (fun _ m _ => fix _ m)] at val
  exact val

end Kit

end OmegaY.PTO.Gap.Comp.Plane
