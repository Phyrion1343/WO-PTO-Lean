import OneYTruth.Gap.CompTable

/-! Exact reindexing of worlds. A call preserves the entire proper prefix
of the closure site. Activating an additional anchor leaves all live input
and output edges in place. -/
namespace OmegaY.PTO.Gap.Comp.World
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : Bands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}
  {w u v : World L X sep} {f g : X → X} {a y z : X}

structure Rebase (W : Bands k r X) (w u : World L X sep) (f : X → X) :
    Prop extends Embed W w w.b u f where
  eq : w.tickets = u.tickets
  bound : u.b ≤ w.b

theorem Rebase.point (m : Rebase W w u f) {x : X} (hx : x ∈ w.points) :
    f x ∈ u.points := m.points _ (by rwa [below_iff])

theorem Rebase.site (m : Rebase W w u f) (hx : w.Site x) :
    u.Site (f x) := m.sites x hx (w.below _ hx.mem)

theorem Rebase.relay (m : Rebase W w u f) (safe : w.Site c)
    (h : Future W u (f c) v g) : Future W w c v (g ∘ f) :=
  m.toEmbed.later safe (w.below _ safe.mem) h

theorem Rebase.raise {P : ℕ → ℕ → Prop} (m : Rebase W w u f) (h : Answer P u.b u.tickets) :
    Answer P w.b w.tickets := m.eq.symm ▸ h.raise m.bound

structure Copy (W : Bands k r X) (w u : World L X sep) (f : X → X)
    (c : X) (i : ℕ) (q : Key k X) : Prop extends Rebase W w u f where
  endpoint : u.b = c
  body : Future W w c u f
  fixed : ∀ z ∈ w.points, z < c → f z = z
  returns : ∀ j t x, x ∈ w.points → Allocation.Supported t w.points →
    Earlier j t i q → W.R j t x w.b → W.R j (move f t) (f x) u.b

theorem copy (W : Bands k r X) (site : w.Site c) (pay : W.R i q c w.b) :
    ∃ u f, Copy W w u f c i q := by
  classical
  obtain ⟨f,mono,lt,fix,inner,last⟩ := supported_reflect W site.mem w.below pay
  have frozen := fix sep w.middle site.high
  have le (z) (hz : z ∈ w.points) : f z ≤ z := by
    rcases lt_or_ge z c with l|l
    · exact (fix z hz l).le
    · exact (lt z hz).le.trans l
  have old (a) (ha : a ∈ w.ord) : a ∈ w.points := (ordinal ha).mem
  have after (x) (hx : w.Site x) : sep < f x :=
    frozen.symm.trans_lt (mono w.middle hx.mem hx.high)
  letI : Nonempty X := ⟨sep⟩
  let slot := fun x => f ∘ w.slot (invFunOn f (w.points : Set X) x)
  have same (x) (h : x ∈ w.points) : slot (f x) = f ∘ w.slot x := by
    dsimp only [slot]
    rw [mono.injOn.leftInvOn_invFunOn h]
  let u : World L X sep := {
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
  have emb (y) (hy : w.Cut y) : Embed W w y u f :=
    ⟨hy,Set.Subset.rfl,fun _ h => Finset.mem_image_of_mem _ (lower h),
      fun _ a _ b l => mono (lower a) (lower b) l,fun _ h => le _ (lower h),
      fun _ h p => fix _ (lower h) (p.trans_lt site.high),fun x hx _ => sites x hx,
      fun _ h _ => Finset.mem_image_of_mem _ h,fun _ h _ => same _ (old _ h),
      fun _ _ _ _ ha hb s => inner _ _ _ _ (lower ha) (lower hb) (s.mono lower)⟩
  refine ⟨u,f,⟨emb w.b w.boundary,rfl,(w.below _ site.mem).le⟩,rfl,
    ⟨emb c site.toCut,le_rfl,?_⟩,fix,last⟩
  intro j t z m h e
  rw [stay h (fun y y' => fix y (lower y') (mem_low.mp y').2),
    fix z (lower m) (mem_low.mp m).2]
  exact e

omit [LinearOrder X] in
@[simp] theorem move_id (q : Key k X) : move id q = q := by
  funext i
  change WithTop.map id (q i) = q i
  cases q i <;> rfl

theorem anchors (W : Bands k r X) (w : World L X sep)
    (s : Finset X) (low : ∀ z ∈ s, z ≤ sep) :
    ∃ u, Rebase W w u id ∧ u.b = w.b ∧ s ⊆ u.points ∧ u.slot = w.slot := by
  let u : World L X sep :=
    { w with
      points := w.points ∪ s
      middle := Finset.mem_union_left _ w.middle
      below := fun x h => (Finset.mem_union.mp h).elim (w.below x)
        (fun p => (low _ p).trans_lt w.boundary.high)
      active := fun a ha j => Finset.mem_union_left _ (w.active a ha j) }
  refine ⟨u,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => Finset.mem_union_left _ (lower h),
    fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => h,
    fun _ _ _ => rfl,?_⟩,rfl,le_rfl⟩,rfl,Finset.subset_union_right,rfl⟩
  · exact fun _ h _ => ⟨⟨h.high,h.whole⟩,Finset.mem_union_left _ h.mem⟩
  · intro j t a b _ _ _ e
    rwa [move_id]

end OmegaY.PTO.Gap.Comp.World
