import OneYTruth.Gap.CompStandard

/-! Retaining both copies. A record below the cut is fixed when
present in the old prefix. Every new record belongs to the region
before the cut. At a later closure we may restrict the resulting
world to the prefix of that closure. -/
namespace OmegaY.PTO.Gap.Comp.World
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : Bands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}
  {w u v : World L X sep} {f g : X → X} {a y z : X}

theorem restrict (W : Bands k r X) (s : w.Site x) :
    ∃ u, Future W w x u id ∧ w.tickets = u.tickets ∧ u.b = x := by
  let u : World L X sep := {
    b := x
    points := w.low x
    ord := w.ord.filter (· < x)
    slot := w.slot
    tickets := w.tickets
    middle := mem_low.mpr ⟨w.middle,s.high⟩
    below := fun _ h => (mem_low.mp h).2
    first := fun _ h => w.first _ (Finset.mem_filter.mp h).1
    inside := fun _ h => w.inside _ (Finset.mem_filter.mp h).1
    active := by
      intro a h j
      obtain ⟨h,l⟩ := Finset.mem_filter.mp h
      exact mem_low.mpr ⟨w.active a h j,s.whole _ h l j⟩
    high := fun _ h => w.high _ (Finset.mem_filter.mp h).1
    across := fun _ h _ g => w.across _ (Finset.mem_filter.mp h).1 _
      (Finset.mem_filter.mp g).1 }
  refine ⟨u,⟨⟨s.toCut,Set.Subset.rfl,fun _ h => h,fun _ _ _ _ l => l,fun _ _ => le_rfl,
    fun _ _ _ => rfl,?_,fun _ h l => Finset.mem_filter.mpr ⟨h,l⟩,
    fun _ _ _ => rfl,?_⟩,le_rfl,?_⟩,rfl,rfl⟩
  · intro y h l
    exact ⟨⟨h.high,fun _ b => h.whole _ (Finset.mem_filter.mp b).1⟩,mem_low.mpr ⟨h.mem,l⟩⟩
  · intro j t a z _ _ _ h
    rwa [move_id]
  · intro j t a _ _ h
    rwa [move_id]

theorem overlay (h : Copy W w u f c i q) (s : w.Site c) :
    ∃ v, Rebase W w v id ∧ v.b = w.b ∧ Embed W u u.b v id := by
  let slot := fun a => if a < c then u.slot a else w.slot a
  have lt (z) (hz : z ∈ u.points) : z < c := (u.below _ hz).trans_eq h.endpoint
  have oa (z) (hz : z ∈ u.ord) : z < c := lt _ (ordinal hz).mem
  have op (z) (hz : z ∈ w.ord) (l : z < c) : z ∈ u.ord := by
    rw [← h.fixed z (ordinal hz).mem l]
    exact h.ord _ hz (w.below _ (ordinal hz).mem)
  have us (z) (hz : z ∈ u.ord) : slot z = u.slot z := if_pos (oa z hz)
  have ws (z) (hz : z ∈ w.ord) : slot z = w.slot z := by
    by_cases l : z < c
    · rw [us _ (op z hz l)]
      have a := h.slots z hz (w.below _ (ordinal hz).mem)
      rw [h.fixed z (ordinal hz).mem l] at a
      exact a.trans (funext fun j => h.fixed _ (w.active _ hz j) (s.whole _ hz l j))
    exact if_neg l
  let v : World L X sep := {
    b := w.b
    points := w.points ∪ u.points
    ord := w.ord ∪ u.ord
    slot := slot
    tickets := w.tickets
    middle := Finset.mem_union_left _ w.middle
    below := fun y a => (Finset.mem_union.mp a).elim (w.below _)
      (fun b => (lt y b).trans (w.below _ s.mem))
    first := by
      intro z hz
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l,w.first _ l]
      rw [us _ l,u.first _ l]
    inside := by
      intro z hz
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l]; exact w.inside _ l
      rw [us _ l]; exact u.inside _ l
    active := by
      intro z hz j
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l]; exact Finset.mem_union_left _ (w.active _ l j)
      rw [us _ l]; exact Finset.mem_union_right _ (u.active _ l j)
    high := fun _ h => (Finset.mem_union.mp h).elim (w.high _) (u.high _)
    across := by
      intro z hz a ha l j
      rcases Finset.mem_union.mp hz with b|b <;> rcases Finset.mem_union.mp ha with d|d
      · rw [ws _ b]; exact w.across _ b _ d l j
      · have zu := op _ b (l.trans (oa _ d))
        rw [us _ zu]; exact u.across _ zu _ d l j
      · rw [us _ b]
        rcases lt_or_ge a c with p|p
        · exact u.across _ b _ (op _ d p) l j
        exact (lt _ (u.active _ b j)).trans_le p
      · rw [us _ b]; exact u.across _ b _ d l j }
  have newer (x) (hx : u.Site x) : v.Site x := by
    refine ⟨⟨hx.high,?_⟩,Finset.mem_union_right _ hx.mem⟩
    intro z hz l j
    have source : z ∈ u.ord :=
      (Finset.mem_union.mp hz).elim (fun b => op _ b (l.trans (lt _ hx.mem))) id
    change slot z j < x
    rw [us _ source]
    exact hx.whole _ source l j
  have older (x) (hx : w.Site x) : v.Site x := by
    rcases lt_or_ge x c with l|l
    · have h' := h.site hx
      rw [h.fixed x hx.mem l] at h'
      exact newer x h'
    refine ⟨⟨hx.high,?_⟩,Finset.mem_union_left _ hx.mem⟩
    intro z hz p j
    change slot z j < x
    rcases Finset.mem_union.mp hz with b|b
    · rw [ws _ b]; exact hx.whole _ b p j
    rw [us _ b]
    exact (lt _ (u.active _ b j)).trans_le l
  refine ⟨v,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => Finset.mem_union_left _ (lower h),
    fun _ _ _ _ l => l,fun _ _ => le_rfl,fun _ _ _ => rfl,fun x hx _ => older x hx,
    fun _ h _ => Finset.mem_union_left _ h,fun _ h _ => ws _ h,?_⟩,rfl,le_rfl⟩,rfl,
    ⟨u.boundary,h.eq.ge,fun _ h => Finset.mem_union_right _ (lower h),
    fun _ _ _ _ l => l,fun _ _ => le_rfl,fun _ _ _ => rfl,fun x hx _ => newer x hx,
    fun _ h _ => Finset.mem_union_right _ h,fun _ h _ => us _ h,?_⟩⟩
  · intro j t a z _ _ _ e
    rwa [move_id]
  · intro j t a z _ _ _ e
    rwa [move_id]

end OmegaY.PTO.Gap.Comp.World
