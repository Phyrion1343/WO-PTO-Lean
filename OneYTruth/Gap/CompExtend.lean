import OneYTruth.Gap.CompLaw

/-! Composition of prefix embeddings, and installation of a fresh block.
The same fresh block can service an ordinary closure site, an ordinal
name, or a comprehension register. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OmegaY.Keys
variable {K r m D k L : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {x c : X} {f g : X → X} {W : Bands k r X}
namespace World
variable {w u v : World L X sep}

theorem Embed.chain (e : Embed W w w.b u f) (h : Embed W u c v g)
    (lt : ∀ z ∈ w.points, f z < c) :
    Embed W w w.b v (g ∘ f) := by
  have into (a) (b : a ∈ w.low w.b) : f a ∈ u.low c :=
    mem_low.mpr ⟨e.points _ b,lt a (lower b)⟩
  refine ⟨w.boundary,e.tickets.trans h.tickets,fun y b => h.points _ (into y b),
    fun _ ha _ hb l => h.mono (into _ ha) (into _ hb) (e.mono ha hb l),
    fun a ha => (h.le _ (into a ha)).trans (e.le _ ha),?_,?_,?_,?_,?_⟩
  · intro a ha p
    exact (h.anchors _ (into _ ha) ((e.le _ ha).trans p)).trans (e.anchors _ ha p)
  · intro a ha p
    exact h.sites _ (e.sites _ ha p) (lt _ ha.mem)
  · intro a ha p
    exact h.ord _ (e.ord _ ha p) (lt _ (ordinal ha).mem)
  · intro a ha p
    rw [comp_apply,h.slots _ (e.ord _ ha p) (lt _ (ordinal ha).mem),e.slots _ ha p]
    rfl
  · intro j t a y m n sup ed
    rw [← move_comp]
    exact h.inner _ _ _ _ (into _ m) (into _ n) (support_map sup into)
      (e.inner _ _ _ _ m n sup ed)

theorem Embed.follow (e : Embed W w w.b u f) (h : Embed W u u.b v g) :
    Embed W w w.b v (g ∘ f) :=
  e.chain h (fun _ m => u.below _ (e.points _ (by rwa [below_iff])))

structure Extended (W : Bands k r X) (w u : World L X sep)
    (e : X) (v : Fin (L+1) → X) : Prop extends Rebase W w u id where
  same : u.b = w.b
  later : ∀ z ∈ w.points, z < e
  reserve : u.Site e
  prior : e < v 0
  new : v 0 ∈ u.ord
  positions : u.slot (v 0) = v

theorem extend (W : Bands k r X) (w : World L X sep) (e : X) (v : Fin (L+1) → X)
    (after : ∀ z ∈ w.points, z < e) (prior : e < v 0) (mono : StrictMono v)
    (below : ∀ j, v j < w.b) : ∃ u, Extended W w u e v := by
  let s := insert e (w.points ∪ Finset.univ.image v)
  let t := insert (v 0) w.ord
  let block := update w.slot (v 0) v
  have incl : w.points ⊆ s :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have old (a) (h : a ∈ w.ord) : a < v 0 := (after _ (ordinal h).mem).trans prior
  have stay (a) (h : a ∈ w.ord) : block a = w.slot a := update_of_ne (old _ h).ne _ _
  have hi := after _ w.middle
  have now : block (v 0) = v := update_self _ _ _
  let u : World L X sep := {
    b := w.b
    points := s
    ord := t
    slot := block
    tickets := w.tickets
    middle := incl w.middle
    below := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact prior.trans (below _)
      rcases Finset.mem_union.mp h with l|l
      · exact w.below _ l
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
      exact below i
    first := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]
      rw [stay _ h,w.first _ h]
    inside := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]; exact mono
      rw [stay _ h]; exact w.inside _ h
    active := by
      intro z h j
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rw [stay _ h]
      exact incl (w.active _ h j)
    high := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hi.trans prior
      exact w.high _ h
    across := by
      intro z h y a l j
      rcases Finset.mem_insert.mp h with rfl|h
      · rcases Finset.mem_insert.mp a with rfl|a
        · exact (lt_irrefl _ l).elim
        · exact (l.not_ge (old _ a).le).elim
      rw [stay _ h]
      rcases Finset.mem_insert.mp a with rfl|a
      · exact (after _ (w.active _ h j)).trans prior
      exact w.across _ h _ a l j
  }
  have prefixCut (x) (hx : w.Cut x) (le : x ≤ e) : u.Cut x := by
    refine ⟨hx.high,?_⟩
    intro y hy l j
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ((l.trans_le le).not_ge prior.le).elim
    change block y j < x
    rw [stay _ hy]
    exact hx.whole _ hy l j
  have reserve : u.Site e :=
    ⟨prefixCut _ ⟨hi,fun _ h _ j => after _ (w.active _ h j)⟩ le_rfl,
      Finset.mem_insert_self _ _⟩
  refine ⟨u,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => incl (lower h),fun _ _ _ _ l => l,
    fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => Finset.mem_insert_of_mem h,
    fun _ h _ => stay _ h,?_⟩,rfl,le_rfl⟩,rfl,after,reserve,prior,Finset.mem_insert_self _ _,now⟩
  · exact fun _ h _ => ⟨prefixCut _ h.toCut (after _ h.mem).le,incl h.mem⟩
  · intro j t a b _ _ _ h
    rwa [move_id]

end World
namespace Setup
variable {T : Setup K r m D X} {w u v : T.State} {p q : Prices.Price K X}

omit [LinearOrder X] in
@[simp] theorem relabel_id (q : Prices.Price K X) : relabel id q = q := by
  simp [relabel]

omit [LinearOrder X] in
theorem relabel_comp (f g : X → X) (q : Prices.Price K X) :
    relabel g (relabel f q) = relabel (g ∘ f) q := by
  simp [relabel,move_comp]

theorem Flow.less (e : T.Flow w u f p) (l : q ≤ p) : T.Flow w u f q :=
  ⟨e.toEmbed,fun _ lt => e.ends _ (lt.trans_le l)⟩

theorem Flow.extend (e : T.Flow w u f p) (h : World.Embed T.W u u.b v id)
    (b : v.b = u.b) : T.Flow w v f p := by
  refine ⟨e.toEmbed.follow h,?_⟩
  intro a l z hz ed s
  rw [b]
  exact e.ends a l z hz ed s

theorem Flow.sub (e : T.Flow w u f p) (h : World.Embed T.W v v.b w id)
    (b : w.b = v.b) : T.Flow v u f p := by
  refine ⟨h.follow e.toEmbed,?_⟩
  intro a l z hz ed s
  rw [← b] at ed
  have m := h.sites z hz (v.below _ hz.mem)
  exact e.ends a l z m ed (s.mono (fun _ l => h.points _ (by rwa [World.below_iff])))

end Setup
end OmegaY.PTO.Gap.Comp
