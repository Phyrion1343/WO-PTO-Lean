import OneYTruth.BareGap.Flow

/-! Stored charges on a finite state and the witnesses used to transport them. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

variable {p q : Grade r m}
theorem Grade.In.map {s t : Finset (Dot (r+1) m)} (h : p.In s)
    (k : ∀ x ∈ s, f x ∈ t) : (p.move f).In t := by
  cases p with
  | pin => exact k _ h
  | _ => trivial

theorem Grade.In.mono {s t : Finset (Dot (r+1) m)} (h : p.In s)
    (k : s ⊆ t) : p.In t := by
  cases p with
  | pin => exact k h
  | _ => trivial

theorem Grade.Paid.restore (e : p.Paid N x c) (d : View w c u f)
    (key : p.In (w.low c)) (hx : x ∈ w.low c) : (p.move f).Paid N (f x) u.b := by
  have := B.room
  cases p with
  | lit => exact ⟨e.1,d.bar _ _ (e.1.trans_le (by omega)) _ hx e.2⟩
  | pin => exact ⟨d.num _ _ (by omega) _ key _ hx e.1,d.full _ _ key _ hx e.2⟩
  | top => exact ⟨e.1,d.bar _ _ e.1 _ hx e.2⟩

theorem Rich.of_id (h : Embed B.W w c u id) : Rich w c u id :=
  ⟨h,fun _ _ _ _ _ e => e,fun _ _ _ _ _ _ _ e => e,fun _ _ _ _ _ _ _ e => e⟩

theorem View.of_id (h : Future B.W w c u id) (k : u.b = c) : View w c u id :=
  ⟨Rich.of_id h.toEmbed,h.bound,fun _ _ _ _ _ e => by rw [k]; exact e,
    fun _ _ _ e => by rw [← k]; exact e,
    fun _ _ _ _ _ e => by rw [k]; exact e⟩

theorem Rich.chain (d : Rich w w.b u f) (e : Rich u c v g)
    (l : ∀ x ∈ w.points, f x < c) : Rich w w.b v (g ∘ f) := by
  have into (x) (hx : x ∈ w.low w.b) : f x ∈ u.low c :=
    mem_low.mpr ⟨d.points _ hx,l x (lower hx)⟩
  exact ⟨d.toEmbed.chain e.toEmbed l,
    fun i _ x _ y t => d.back i _ x _ y (e.back i _ (into _ x) _ (into _ y) t),
    fun i j k _ x _ y t => e.num i j k _ (into _ x) _ (into _ y)
      (d.num i j k _ x _ y t),
    fun i _ a _ x _ y t => e.line i _ (into _ a) _ (into _ x) _ (into _ y)
      (d.line i _ a _ x _ y t)⟩

theorem Rich.follow (d : Rich w w.b u f) (e : Rich u u.b v g) : Rich w w.b v (g ∘ f) :=
  d.chain e (fun _ m => u.below _ (d.points _ (by rwa [below_iff])))

theorem Flow.extend (d : Flow w u f p) (b : Embed B.W u u.b v id)
    (eq : v.b = u.b) : Flow w v f p := by
  refine ⟨d.toRich.follow (Rich.of_id b),by rw [eq]; exact d.arms,by rw [eq]; exact d.backEnd,?_⟩
  rw [eq]
  exact d.ends

theorem Flow.thenTop (d : Flow w u f (.top i)) (e : Flow u v g (.top i)) :
    Flow w v (g ∘ f) (.top i) := by
  refine ⟨d.toRich.follow e.toRich,fun l _ x _ t =>
    e.arms l _ (d.point x) trivial (d.arms l _ x trivial t),fun l _ x _ t => d.backEnd l _ x trivial
    (e.backEnd l _ (d.point x) trivial t),?_⟩
  intro q l key x hx t
  rw [← Grade.compose]
  exact e.ends _ (by cases q <;> exact l) (d.support key) _ (d.point hx)
    (d.ends _ l key _ hx t)

end OmegaY.PTO.Gap.Comp.Plane
