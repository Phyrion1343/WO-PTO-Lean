import OneYTruth.BareGap.Compre

/-! Keep the continuation fixed and move the unbounded witness below the common marker. -/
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

theorem copy_public (m : T.Mark w c p) (ok : Ready w w.b v)
    (a : T.Holds w d (label .outer v p)) :
    ∃ u f, World.Rebase T.B.W w u id ∧ u.b = w.b ∧ T.Route w u id ∧
      World.Embed T.B.W w w.b u f ∧ (∀ z ∈ w.points, z < c → f z = z) ∧
      (∀ z ∈ w.points, f z < c) ∧ T.Holds u d (label .outer (Store.map f v) p) := by
  obtain ⟨z,f,h,s⟩ := copied m.toSite m.edge
  obtain ⟨u,e,b,g⟩ := World.overlay h m.toSite
  have route : T.Route w u id := by
    refine ⟨Rich.of_id e.toEmbed,?_,?_,?_⟩
    · exact fun _ _ _ _ l => by rw [b]; exact l
    · exact fun _ _ _ _ l => by rw [← b]; exact l
    intro q _ _ y _ edge
    rwa [Grade.move_id,id_eq,b]
  have l : (Grade.top (guard p)).Paid (cap D+4) z.b u.b := by rw [h.endpoint,b]; exact m.edge
  have step : Flow w u f (.top (guard p)) := by
    apply over (s.toRich.follow (Rich.of_id g)) l (fun _ hx => z.below _ (h.point hx))
    · exact fun i x hx => s.backEnd i x hx trivial
    · exact fun i x hx => s.arms i x hx trivial
    · exact s.ends
  exact ⟨u,f,e,b,route,step.toEmbed,h.fixed,
    fun _ z' => (z.below _ (h.point z')).trans_eq h.endpoint,form step ok a (public_lt _ _ _ _)⟩

end Kit

end OmegaY.PTO.Gap.Comp.Plane
