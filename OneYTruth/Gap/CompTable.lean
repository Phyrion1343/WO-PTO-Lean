import OneYTruth.Gap.CompAnswer

/-! A finite live diagram. A prefix embedding preserves every internal
edge whose key occurs in the diagram. In particular an embedding into
a cut preserves a stored body even if it receives arguments from the
other side of that cut. -/
namespace OmegaY.PTO.Gap.Comp
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : Bands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}

def move (f : X → X) (q : Key k X) : Key k X :=
  toLex (fun j => WithTop.map f (q j))

omit [LinearOrder X] in
theorem move_comp (f g : X → X) (q : Key k X) :
    move g (move f q) = move (g ∘ f) q := by
  funext i
  change WithTop.map g (WithTop.map f (q i)) = WithTop.map _ _
  cases q i <;> rfl

omit [LinearOrder X] in
theorem move_eval (f : X → X) (v : Template k n) (a : Fin n → X) :
    move f (eval v a) = eval v (f ∘ a) := by
  funext i
  simp only [move,OmegaY.Keys.eval,Pi.toLex_apply]
  cases v i <;> rfl

omit [LinearOrder X] in
theorem stay {f : X → X} (a : Allocation.Supported q s)
    (fix : ∀ z ∈ s, f z = z) : move f q = q := by
  funext i
  change WithTop.map f (q i) = q i
  cases h : q i with
  | top => rfl
  | coe z => simp [fix z (a _ _ h)]

theorem supported_reflect (W : Bands k r X) (cx : c ∈ s)
    (below : ∀ x ∈ s, x < b) (e : W.R i q c b) :
    ∃ f : X → X, StrictMonoOn f (↑s : Set X) ∧
      (∀ x ∈ s, f x < c) ∧ (∀ x ∈ s, x < c → f x = x) ∧
      (∀ j t x y, x ∈ s → y ∈ s → Allocation.Supported t s →
        W.R j t x y → W.R j (move f t) (f x) (f y)) ∧
      ∀ j t x, x ∈ s → Allocation.Supported t s → Earlier j t i q →
        W.R j t x b → W.R j (move f t) (f x) c := by
  obtain ⟨f,m,l,z,h,g⟩ := on_set W s cx below e
    (fun a => (s.orderIsoOfFin rfl a).val) (fun a => (s.orderIsoOfFin rfl a).2)
  refine ⟨f,m,l,z,?_,?_⟩
  · intro j t x y a d u
    obtain ⟨v,rfl⟩ := u.template
    rw [move_eval]
    exact h _ _ x a y d
  · intro j t x a u
    obtain ⟨v,rfl⟩ := u.template
    rw [move_eval]
    exact g _ _ x a

/-- Only ordinates need to be blocks. Every location can be frozen by
its first point. The support also includes finitely many static anchors. -/
structure World (L : ℕ) (X : Type) [LinearOrder X] (sep : X) where
  b : X
  points : Finset X
  ord : Finset X
  slot : X → Fin (L+1) → X
  tickets : Set ℕ
  middle : sep ∈ points
  below : ∀ x ∈ points, x < b
  first : ∀ a ∈ ord, slot a 0 = a
  inside : ∀ a ∈ ord, StrictMono (slot a)
  active : ∀ a ∈ ord, ∀ j, slot a j ∈ points
  high : ∀ a ∈ ord, sep < a
  across : ∀ a ∈ ord, ∀ z ∈ ord, a < z → ∀ j, slot a j < z

namespace World
variable {w u v : World L X sep} {f g : X → X} {a y z : X}

def low (w : World L X sep) (c : X) := w.points.filter (· < c)

@[simp] theorem mem_low : x ∈ w.low c ↔ x ∈ w.points ∧ x < c :=
  Finset.mem_filter

theorem lower : w.low c ⊆ w.points := Finset.filter_subset _ _
theorem below_iff : w.low w.b = w.points := Finset.filter_true_of_mem w.below

structure Cut (w : World L X sep) (c : X) : Prop where
  high : sep < c
  whole : ∀ a ∈ w.ord, a < c → ∀ j, w.slot a j < c

structure Site (w : World L X sep) (c : X)  : Prop extends Cut w c where
  mem : c ∈ w.points

theorem boundary (w : World L X sep) : w.Cut w.b :=
  ⟨w.below _ w.middle,fun a ha _ j => w.below _ (w.active a ha j)⟩

theorem ordinal (h : a ∈ w.ord) : w.Site a :=
  ⟨⟨w.high a h,fun z h' l j => w.across z h' a h l j⟩,w.first a h ▸ w.active a h 0⟩

structure Embed (W : Bands k r X) (w : World L X sep) (c : X)
    (u : World L X sep) (f : X → X) : Prop where
  cut : w.Cut c
  tickets : w.tickets ⊆ u.tickets
  points : ∀ x ∈ w.low c, f x ∈ u.points
  mono : StrictMonoOn f (↑(w.low c) : Set X)
  le : ∀ x ∈ w.low c, f x ≤ x
  anchors : ∀ x ∈ w.low c, x ≤ sep → f x = x
  sites : ∀ x, w.Site x → x < c → u.Site (f x)
  ord : ∀ a ∈ w.ord, a < c → f a ∈ u.ord
  slots : ∀ a ∈ w.ord, a < c → u.slot (f a) = f ∘ w.slot a
  inner : ∀ j t x y, x ∈ w.low c → y ∈ w.low c → Allocation.Supported t (w.low c) →
    W.R j t x y → W.R j (move f t) (f x) (f y)

structure Future (W : Bands k r X) (w : World L X sep) (c : X)
    (u : World L X sep) (f : X → X)  : Prop extends Embed W w c u f where
  bound : u.b ≤ c
  edge : ∀ j t x, x ∈ w.low c → Allocation.Supported t (w.low c) →
    W.R j t x c → W.R j (move f t) (f x) u.b

theorem Embed.into (e : Embed W w c u f) (z : y ∈ w.low c) (x : X)
    (h : x ∈ w.low y) : f x ∈ u.low (f y) := by
  obtain ⟨hx,l⟩ := mem_low.mp h
  have old : x ∈ w.low c := mem_low.mpr ⟨hx,l.trans (mem_low.mp z).2⟩
  exact mem_low.mpr ⟨e.points x old,e.mono old z l⟩

omit [LinearOrder X] in
theorem support_map {s' : Finset X} (a : Allocation.Supported q s)
    (h : ∀ x ∈ s, f x ∈ s') : Allocation.Supported (move f q) s' := by
  intro j y eq
  change WithTop.map f (q j) = ↑y at eq
  cases m : q j with
  | top => simp [m] at eq
  | coe x =>
    rw [m] at eq
    exact WithTop.coe_injective eq ▸ h x (a _ _ m)

theorem low_subset (le : y ≤ c) : w.low y ⊆ w.low c := by
  intro x h
  obtain ⟨p,l⟩ := mem_low.mp h
  exact mem_low.mpr ⟨p,l.trans_le le⟩

/-- A later instantiation of a moved closure can be used as an
instantiation of its original body. No transfer of a control edge
to the *outer* endpoint is needed. -/
theorem Embed.later (e : Embed W w c u f) (atx : w.Site x) (xc : x < c)
    (h : Future W u (f x) v g) : Future W w x v (g ∘ f) := by
  have hz : x ∈ w.low c := mem_low.mpr ⟨atx.mem,xc⟩
  have l : w.low x ⊆ w.low c := low_subset xc.le
  have into := e.into hz
  have lt (a) (m : a ∈ w.points) (p : a < x) : f a < f x :=
    (mem_low.mp (into _ (mem_low.mpr ⟨m,p⟩))).2
  refine ⟨⟨atx.toCut,e.tickets.trans h.tickets,fun y b => h.points _ (into y b),
    fun a ha z hz l' => h.mono (into _ ha) (into _ hz) (e.mono (l ha) (l hz) l'),
    fun a ha => (h.le _ (into a ha)).trans (e.le _ (l ha)),?_,?_,?_,?_,?_⟩,
    h.bound.trans (e.le _ hz),?_⟩
  · intro a ha p
    exact (h.anchors _ (into _ ha) ((e.le _ (l ha)).trans p)).trans (e.anchors _ (l ha) p)
  · intro a ha p
    exact h.sites _ (e.sites _ ha (p.trans xc)) (lt _ ha.mem p)
  · intro a ha p
    exact h.ord _ (e.ord _ ha (p.trans xc)) (lt _ (ordinal ha).mem p)
  · intro a ha p
    rw [comp_apply,h.slots _ (e.ord _ ha (p.trans xc)) (lt _ (ordinal ha).mem p),
      e.slots _ ha (p.trans xc)]
    rfl
  · intro j t a y m n sup ed
    rw [← move_comp]
    exact h.inner _ _ _ _ (into _ m) (into _ n) (support_map sup into)
      (e.inner _ _ _ _ (l m) (l n) (sup.mono l) ed)
  · intro j t a m sup ed
    rw [← move_comp]
    exact h.edge _ _ _ (into _ m) (support_map sup into)
      (e.inner _ _ _ _ (l m) hz (sup.mono l) ed)

end World
end OmegaY.PTO.Gap.Comp
