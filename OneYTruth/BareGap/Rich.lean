import OneYTruth.BareGap.Plane

/-! Internal dynamic links and transport of the stored environment. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

structure Rich (w : B.State L) (c : Dot (r+1) m) (u : B.State L)
    (f : Dot (r+1) m → Dot (r+1) m) : Prop extends Embed B.W w c u f where
  back : ∀ i, ∀ x ∈ w.low c, ∀ y ∈ w.low c, Line i (f x) (f x) (f y) → Line i x x y
  num : ∀ i j, j < N → ∀ x ∈ w.low c, ∀ y ∈ w.low c, Bar i j x y → Bar i j (f x) (f y)
  line : ∀ i, ∀ a ∈ w.low c, ∀ x ∈ w.low c, ∀ y ∈ w.low c,
    Line i a x y → Line i (f a) (f x) (f y)

structure View (w : B.State L) (c : Dot (r+1) m) (u : B.State L)
    (f : Dot (r+1) m → Dot (r+1) m) : Prop extends Rich w c u f where
  bound : u.b ≤ c
  bar : ∀ i j, j < N → ∀ x ∈ w.low c, Bar i j x c → Bar i j (f x) u.b
  ret : ∀ i, ∀ x ∈ w.low c, Line i (f x) (f x) u.b → Line i x x c
  full : ∀ i, ∀ a ∈ w.low c, ∀ x ∈ w.low c, Line i a x c → Line i (f a) (f x) u.b

theorem View.future (h : View w c u f) : Future B.W w c u f :=
  ⟨h.toEmbed,h.bound,fun _ _ _ p _ e => ⟨e.1,h.bar _ _ e.1 _ p e.2⟩⟩

theorem Rich.later (e : Rich w c u f) (sx : w.Site x) (xc : x < c)
    (h : View u (f x) v g) : View w x v (g ∘ f) := by
  have hz : x ∈ w.low c := mem_low.mpr ⟨sx.mem,xc⟩
  have l : w.low x ⊆ w.low c := low_subset xc.le
  have z := e.into hz
  have m := e.toEmbed.later sx xc h.future
  exact ⟨⟨m.toEmbed,
    fun i _ p _ q t => e.back i _ (l p) _ (l q) (h.back i _ (z _ p) _ (z _ q) t),
    fun i j d _ p _ q t => h.num i j d _ (z _ p) _ (z _ q) (e.num _ _ d _ (l p) _ (l q) t),
    fun i _ a _ p _ q t => h.line i _ (z _ a) _ (z _ p) _ (z _ q)
      (e.line _ _ (l a) _ (l p) _ (l q) t)⟩,m.bound,
    fun i j d _ p t => h.bar i j d _ (z _ p) (e.num _ _ d _ (l p) _ hz t),
    fun i _ p t => e.back i _ (l p) _ hz (h.ret i _ (z _ p) t),
    fun i _ a _ p t => h.full i _ (z _ a) _ (z _ p) (e.line _ _ (l a) _ (l p) _ hz t)⟩

structure Shift (w u : B.State L) (f : Dot (r+1) m → Dot (r+1) m) : Prop
    extends Rich w w.b u f where
  eq : w.tickets = u.tickets
  bound : u.b ≤ w.b

theorem Shift.rebase (h : Shift w u f) : Rebase B.W w u f :=
  ⟨h.toEmbed,h.eq,h.bound⟩

end OmegaY.PTO.Gap.Comp.Plane
