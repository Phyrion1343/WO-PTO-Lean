import OneYTruth.BareGap.Rich
import OneYTruth.BareGap.ExactIndex

/-! One simultaneous reindexing into a live cut, including the old frame. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

theorem mirror (site : w.Site c) (p : ExactIndex w.points N c f) :
    ∃ u : B.State L, Shift w u f ∧ u.b = c ∧ View w c u f := by
  classical
  have mono := p.mono
  have lt := p.below
  have fix := p.fixed
  have frozen := fix B.sep w.middle site.high
  have le (z) (hz : z ∈ w.points) : f z ≤ z := by
    rcases lt_or_ge z c with l|l
    · exact (fix z hz l).le
    · exact (lt z hz).le.trans l
  have old (a) (ha : a ∈ w.ord) : a ∈ w.points := (ordinal ha).mem
  have after (x) (hx : w.Site x) : B.sep < f x :=
    frozen.symm.trans_lt (mono w.middle hx.mem hx.high)
  letI : Nonempty (Dot (r+1) m) := ⟨B.sep⟩
  let slot := fun x => f ∘ w.slot (invFunOn f (w.points : Set (Dot (r+1) m)) x)
  have same (x) (h : x ∈ w.points) : slot (f x) = f ∘ w.slot x := by
    dsimp only [slot]
    rw [mono.injOn.leftInvOn_invFunOn h]
  let u : World L (Dot (r+1) m) B.sep := {
    b := c
    points := w.points.image f
    ord := w.ord.image f
    slot := slot
    tickets := w.tickets
    middle := Finset.mem_image.mpr ⟨_,w.middle,frozen⟩
    below := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact lt _ ha
    first := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha),comp_apply,w.first _ ha]
    inside := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha)]
      exact fun j l p => mono (w.active a ha j) (w.active a ha l) (w.inside _ ha p)
    active := by
      intro z h j
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha)]
      exact Finset.mem_image_of_mem _ (w.active a ha j)
    high := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact after _ (ordinal ha)
    across := by
      intro z h x l m j
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp l
      rw [same _ (old _ ha)]
      exact mono (w.active a ha j) (old _ hb)
        (w.across a ha b hb ((mono.lt_iff_lt (old _ ha) (old _ hb)).mp m) j)
  }
  have sites (x) (hx : w.Site x) : u.Site (f x) := by
    refine ⟨⟨after _ hx,?_⟩,Finset.mem_image_of_mem _ hx.mem⟩
    intro a ha p j
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    change slot (f z) j < f x
    rw [same _ (old _ hz)]
    exact mono (w.active _ hz j) hx.mem
      (hx.whole z hz ((mono.lt_iff_lt (old _ hz) hx.mem).mp p) j)
  have emb (y) (hy : w.Cut y) : Embed B.W w y u f :=
    ⟨hy,Set.Subset.rfl,fun _ h => Finset.mem_image_of_mem _ (lower h),
      fun _ a _ b l => mono (lower a) (lower b) l,fun _ h => le _ (lower h),
      fun _ h p => fix _ (lower h) (p.trans_lt site.high),fun x hx _ => sites x hx,
      fun _ h _ => Finset.mem_image_of_mem _ h,fun _ h _ => same _ (old _ h),
      fun _ _ _ _ ha hb _ e => ⟨e.1,p.num _ _ e.1 _ (lower ha) _ (lower hb) e.2⟩⟩
  have rich (y) (hy : w.Cut y) : Rich w y u f :=
    ⟨emb y hy,fun _ _ a _ b => p.back _ _ (lower a) _ (lower b),fun _ _ d _ a _ b => p.num _ _ d _ (lower a) _ (lower b),
     fun _ _ z _ a _ b => p.line _ _ (lower z) _ (lower a) _ (lower b)⟩
  refine ⟨u,⟨rich w.b w.boundary,rfl,(w.below _ site.mem).le⟩,rfl,
    rich c site.toCut,le_rfl,?_,?_,?_⟩
  · intro i j _ z hz e
    rw [fix z (lower hz) (mem_low.mp hz).2]
    exact e
  · intro i z hz e
    rw [fix z (lower hz) (mem_low.mp hz).2] at e
    exact e
  · intro i a ha z hz e
    rw [fix z (lower hz) (mem_low.mp hz).2,fix a (lower ha) (mem_low.mp ha).2]
    exact e

end OmegaY.PTO.Gap.Comp.Plane
