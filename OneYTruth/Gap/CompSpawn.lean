import OneYTruth.Gap.CompExtend

/-! Allocation with a reserve selected after the copy. Interior keys
of captured references are returned before the new closure is tested.
This permits a body to run at any later copy of the closure. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u v : T.State} {x c : X} {f g : X → X}
  {p q t : Prices.Price K X}

structure Spawn (T : Setup K r m D X) (w u : T.State) (f : X → X)
    (p q : Prices.Price K X) (x : X) : Prop extends Flow T w u f p where
  eq : w.tickets = u.tickets
  lt : u.b < w.b
  new : x ∈ u.ord
  after : ∀ a ∈ w.points, f a < x
  edge : T.Edge q x u.b
  pay : T.Pay u q
  stored : ∀ v g, World.Future T.W u x v g →
    T.Flow w v (g ∘ f) p ∧ T.Pay v (relabel g q)

/-- Build the new reserve and record from a reflected diagram.
The reserve price has already been chosen at this point. -/
theorem spawnAt (control : T.Edge p u.b w.b) (a : T.Flow w u f p)
    (eq : w.tickets = u.tickets) (l : q < p) (fit : FitsAt q u.b)
    (sup : T.inWorld u q) : ∃ v x, T.Spawn w v f p q x ∧
      (∀ z ∈ u.points, z ∈ v.points ∧ z < x) ∧ (∀ a ∈ u.ord, u.slot a = v.slot a) := by
  let L := Prices.width D
  have e : T.Edge q u.b w.b := control.less l fit
  obtain ⟨b,slots⟩ := Allocation.slots control (Prices.earlier.mp l) e sup u.below (L+2)
  obtain ⟨v,body⟩ := World.extend T.W u (b 0) (fun i => b i.succ)
    (fun _ h => slots.after _ h 0) (slots.mono (Fin.succ_pos _))
    (fun _ _ h => slots.mono (Fin.succ_lt_succ_iff.mpr h))
    (fun _ => (T.W.valid (slots.toCut _)).2.2)
  let x := b (Fin.succ (0 : Fin (L+1)))
  have fresh : x ∈ v.ord := body.new
  have old (a) (ha : a ∈ u.points) : a ∈ v.low x :=
    World.mem_low.mpr ⟨body.point ha,(body.later _ ha).trans body.prior⟩
  have stay (z) (h : z ∈ w.points) : f z ∈ u.points :=
    a.points _ (by rwa [World.below_iff])
  have before (z) (h : z ∈ w.points) : f z < x := (World.mem_low.mp (old _ (stay z h))).2
  refine ⟨v,x,⟨a.extend body.toEmbed body.same,eq.trans body.eq,
    body.same.trans_lt control.lt,fresh,before,?_,?_,?_⟩,
    fun _ h => World.mem_low.mp (old _ h),fun a h =>
      (body.slots _ h (u.below _ (World.ordinal h).mem)).symm⟩
  · rw [body.same]; exact slots.toCut _
  · rw [Pay,body.same]; exact ⟨_,body.reserve,slots.toCut _⟩
  intro y g h
  refine ⟨⟨(a.extend body.toEmbed body.same).toEmbed.chain h.toEmbed before,?_⟩,
    g (b 0),h.sites _ body.reserve body.prior,?_⟩
  · intro t lt z hz rel key
    rw [← relabel_comp]
    have pos := stay _ hz.mem
    have support := World.support_map key stay
    exact h.edge _ _ _ (old _ pos) (support.mono (fun _ m => old _ m))
      (slots.capture _ _ _ pos support (a.ends t lt _ hz rel key) _)
  · exact h.edge _ _ _ (World.mem_low.mpr ⟨body.reserve.mem,body.prior⟩)
      (sup.mono (fun _ m => old _ m)) (slots.between _ _ (Fin.succ_pos _))

/-- Extra anchors are activated on demand, before the control cut. -/
theorem spawn (T : Setup K r m D X) {w : T.State} (pay : T.Pay w p)
    (s : Finset X) (low : ∀ z ∈ s, z ≤ T.A.sep)
    (next : (u : T.State) → (X → X) → Prices.Price K X)
    (ok : ∀ u f, T.Flow w u f p → s ⊆ u.points →
      next u f < p ∧ FitsAt (next u f) u.b ∧ T.inWorld u (next u f)) :
    ∃ u f v x, T.Spawn w v f p (next u f) x ∧ s ⊆ v.points ∧
      (∀ z ∈ s, z < x) ∧ (∀ a ∈ u.ord, u.slot a = v.slot a) := by
  obtain ⟨b,site,e⟩ := pay
  obtain ⟨z,g,h,sub,_⟩ := World.anchors T.W w s low
  have ed : T.Edge p b z.b := h.symm ▸ e
  obtain ⟨u,f,m⟩ := World.copy T.W (g.site site) ed
  have inner (l) (hl : l ∈ s) : f l = l := m.fixed _ (sub hl) ((low _ hl).trans_lt site.high)
  have names : s ⊆ u.points := fun _ hl => inner _ hl ▸ m.point (sub hl)
  have a := (copy_flow p m).sub g.toEmbed h
  obtain ⟨l,fit,sup⟩ := ok u f a names
  have orig : T.Edge p u.b w.b := by rw [m.endpoint]; exact e
  obtain ⟨v,x,body,inc,slots⟩ := spawnAt orig a (g.eq.trans m.eq) l fit sup
  exact ⟨u,f,v,x,body,fun _ hl => (inc _ (names hl)).1,
    fun _ hl => (inc _ (names hl)).2,slots⟩

end OmegaY.PTO.Gap.Comp.Setup
