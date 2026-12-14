import OneYTruth.Gap.CompSpawn

/-! Price support for a newly installed contract. A single anchor
suffices in addition to the physical coordinates already present. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f g : X → X}
  {p q : Prices.Price K X} {k : Aux.Keys K X} {M : Mode K r X}
  {v : Store K r m X} {d : Bool} {t : Tag K r m X}

theorem dyn_fits {b} (present : Present w b k) (ok : Monotone k)
    (cut : w.Cut b) (j d) : FitsAt (T.dyn w j k d) b ∧ T.inWorld w (T.dyn w j k d) := by
  let a := fun i => if i = Fin.last K then Prices.Grid.index D d else 0
  have step (l i) (li : l ≤ i) : w.slot (k l) (a l) ≤ w.slot (k i) (a i) := by
    rcases (ok li).lt_or_eq with h|h
    · have low := w.across _ (present l).1 _ (present i).1 h (a l)
      exact low.le.trans ((w.first _ (present i).1).symm.trans_le
        ((w.inside _ (present i).1).monotone (Fin.zero_le _)))
    rw [h]
    apply (w.inside _ (present i).1).monotone
    rcases li.lt_or_eq with hl|rfl
    · have ne : l ≠ Fin.last K := (hl.trans_le (Fin.le_last _)).ne
      simp [a,ne]
    exact le_rfl
  have both (i : Fin (K+1)) (z : X) (e : (ofLex (T.dyn w j k d)).2 i = ↑z) :
      z ≤ b ∧ z ∈ w.points := by
    have eq : w.slot (k i) (a i) = z := WithTop.coe_injective e
    rw [← eq]
    exact ⟨(cut.whole _ (present i).1 (present i).2 _).le,w.active _ (present i).1 _⟩
  exact ⟨⟨fun l i h => WithTop.coe_le_coe.mpr (step _ _ h),fun i z e => (both i z e).1⟩,
    fun i z e => (both i z e).2⟩

def extra (d : Bool) : Tag K r m X → ℕ
  | .imp .outer _ p q => 4*(max p.shape.depth q.shape.depth+1)+tick d
  | .all .outer _ _ _ p => 4*(p.shape.depth+1)+tick d
  | _ => tick d

theorem extra_map (f : X → X) (d) (t : Tag K r m X) : extra d (t.map f) = extra d t := by
  cases t with
  | imp M | all M => cases M <;> rfl
  | _ => rfl

theorem fixed_in (j) (h : T.anchor n ∈ w.points) : T.inWorld w (T.fixed j n) := by
  intro a z eq
  have e : T.anchor n = z := WithTop.coe_injective eq
  exact e ▸ h

theorem Physical.fits (h : T.Physical w x t) (cut : w.Cut x)
    (a : T.anchor (extra d t) ∈ w.points) :
    FitsAt (T.charge w d t) x ∧ T.inWorld w (T.charge w d t) := by
  cases t with
  | imp M | all M =>
    cases M with
    | outer => exact ⟨T.fixed_fit _ _ cut.high,fixed_in _ a⟩
    | localAt => exact dyn_fits h.1.1 h.1.2 cut _ _
  | query => exact dyn_fits h.1 h.2.1 cut _ _
  | _ => exact ⟨T.fixed_fit _ _ cut.high,fixed_in _ a⟩

theorem physical (ok : Ready w x v) (h : M.present w x)
    (p : F K r m) : T.Physical w x (label M v p) := by
  cases p with
  | imp | all => exact ⟨h,ok.prior _⟩
  | atom a =>
    have bit (b : Prop) : T.Physical w x (.bit b) := by
      unfold Tag.bit
      split <;> trivial
    cases a with
    | bot => trivial
    | mem i j => exact ok .set j
    | call i s a =>
      rw [label,evalAtom]
      split
      next yes =>
        exact ⟨ok.key s,yes.1,fun j => ok .set (a.real j),fun j => ok .ord (a.ord j)⟩
      next => trivial
    | _ => exact bit _

theorem Spawn.prior (a : T.Spawn w u f p q x) (ok : Ready w w.b v) :
    Ready u x (Store.map f v) := by
  intro s i
  have m := a.live le_rfl (fun z hz _ => a.after z hz.mem) (ok s i)
  cases s <;> exact m

theorem Spawn.precedes (a : T.Spawn w u f p q x) (h : M.present w w.b) :
    (M.map f).present u x := by
  cases M with
  | outer => trivial
  | localAt j t =>
    exact ⟨fun i => ⟨a.ord _ (h.1 i).1 (h.1 i).2,
      a.after _ (World.ordinal (h.1 i).1).mem⟩,(a.ordered h.1).mpr h.2⟩

theorem Spawn.ready (a : T.Spawn w u f p q x) (ok : Ready w w.b v) (h : M.present w w.b)
    (b : F K r m) : T.Physical u x ((label M v b).map f) := by
  rw [← a.toEmbed.label h ok]
  exact physical (a.prior ok) (a.precedes h) _

theorem Spawn.weaken (a : T.Spawn w u f p q x) {b : Prices.Price K X}
    (l : b ≤ p) : T.Spawn w u f b q x :=
  ⟨a.toFlow.less l,a.eq,a.lt,a.new,a.after,a.edge,a.pay,fun z g e =>
    ⟨((a.stored z g e).1).less l,(a.stored z g e).2⟩⟩

theorem spawn_static (pay : T.Pay w p) {j} (l : T.fixed j n < p) (i : ℕ) :
    ∃ u f x, T.Spawn w u f p (T.fixed j n) x ∧
      T.anchor i ∈ u.low x ∧ T.anchor n ∈ u.low x := by
  let s : Finset X := {T.anchor i,T.anchor n}
  have low (z) (hz : z ∈ s) : z ≤ T.A.sep := by
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact (T.A.below _).le
  have one : T.anchor i ∈ s := Finset.mem_insert_self _ _
  have two : T.anchor n ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨_,f,u,x,a,sub,lt,_⟩ := T.spawn pay s low (fun _ _ => T.fixed j n)
    (fun _ _ _ inc => ⟨l,T.fixed_fit _ _ (World.boundary _).high,fixed_in _ (inc two)⟩)
  exact ⟨u,f,x,a,World.mem_low.mpr ⟨sub one,lt _ one⟩,World.mem_low.mpr ⟨sub two,lt _ two⟩⟩

theorem Spawn.body {j} (a : T.Spawn w u f p (T.fixed j n) x)
    (b : T.anchor n ∈ u.low x) {z} (e : World.Future T.W u x z g) :
    T.Flow w z (g ∘ f) p ∧ T.Pay z (T.fixed j n) := by
  obtain ⟨l,r⟩ := a.stored _ _ e
  rw [← fixed_map e.toEmbed j n (fixed_in _ (World.lower b))] at r
  exact ⟨l,r⟩

end OmegaY.PTO.Gap.Comp.Setup
