import OneYTruth.WeakTR.PortAccount

/-! Reattach an updated final child forest, preserving all other history nodes and changing just the host mark. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


structure Replaced (u v p f l q w t : Obj A) : Prop where
  parent : SameBefore u p q
  word : ∀ z, mem z u → ∀ y, lookup f z y ↔ lookup w z y
  other : ∀ z, mem z u → z ≠ v → ∀ y, lookup l z y ↔ lookup t z y
  kind : ∀ k, Kind t v k → Kind l v k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WriteMark.kind (r : Exact (WriteMark l₀ i m) d l₂)
    (h : mem j d) (p : Kind l₀ j k) : Kind l₂ j k := by
  obtain ⟨_,q⟩ := p
  by_cases t : j = i
  · exact ⟨_,r.get.mpr ⟨h,_,_,q,.inl ⟨t,rfl⟩⟩⟩
  exact ⟨_,r.get.mpr ⟨h,_,_,q,.inr ⟨t,rfl⟩⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WriteMark.written (r : Exact (WriteMark l₀ i m) d l₂)
    (h : mem i d) (p : MarkAt l₀ i k) : MarkAt l₂ i m := by
  obtain ⟨_,q⟩ := p
  exact ⟨_,r.get.mpr ⟨h,_,_,q,.inl ⟨rfl,rfl⟩⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WriteMark.other (r : Exact (WriteMark l₀ i m) d l₂)
    (h : mem j d) (n : j ≠ i) (p : MarkAt l₀ j k) : MarkAt l₂ j k := by
  obtain ⟨_,q⟩ := p
  exact ⟨_,r.get.mpr ⟨h,_,_,q,.inr ⟨n,rfl⟩⟩⟩

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

variable (old : Tip D p₀ e p₁ i u) (host : D i v)
    (tgt : Frame e' p₂ W₀ l₂) (new₀ : Tip D p₀ e' p₂ i u)
    (same : Replaced u v p₁ f' l₁ p₂ W₀ l₂)
include old host tgt new₀ same

theorem Projection.replace
    (vw : Frame d p₀ f l₃) (ww : Exact (WriteMark l₀ i n₀) d l₃)
    (h₁ : MarkAt l₂ v m)
    (r : Receipt J D scene g h a p₀ i v e' p₂ W₀ l₂ m n₀) :
    Projection J D scene g h a d p₀ f l₃ e' p₂ W₀ l₂ := by
  have sp := old.spine pr.spine tgt.tree new₀.limit same.parent
  refine ⟨vw,tgt,sp,?_,?_,?_,?_⟩
  · intro z l
    by_cases b : mem z u
    · rcases pr.cover z (old.limit.down pr.raw.tree.ord b) with p|⟨j,t⟩
      · exact .inl p
      exact .inr ⟨j,(same.parent.hidden s pr.raw.tree old.limit tgt.tree new₀.limit b).mp t⟩
    exact .inr ⟨_,(new₀.range z l).mpr b⟩
  · intro j z x y t b c
    exact pr.word t b ((same.word _ (old.prior _ _ t) _).mpr c)
  · intro j z k t b
    refine WriteMark.kind ww (sp.ends t).1 (pr.kind t ?_)
    by_cases q : z = v
    · subst z
      exact same.kind _ b
    obtain ⟨_,p⟩ := b
    exact ⟨_,(same.other _ (old.prior _ _ t) q _).mpr p⟩
  intro j z x y t b c
  obtain ⟨_,a₀⟩ := pr.vis.mark (sp.ends t).1
  by_cases q : j = i
  · subst j
    have ze := sp.single t host
    subst z
    obtain rfl := b.unique tgt.data.single h₁
    obtain rfl := c.unique vw.data.single (WriteMark.written ww (sp.ends host).1 a₀)
    exact r
  obtain rfl := c.unique vw.data.single (WriteMark.other ww (sp.ends t).1 q a₀)
  have ne : z ≠ v := by
    rintro rfl
    exact q (sp.inj vw.tree.ord t host)
  obtain ⟨_,b⟩ := b
  have x₀ := pr.charge t ⟨_,(same.other _ (old.prior _ _ t) ne _).mpr b⟩ a₀
  refine x₀.other s pr.spine pr.vis.tree pr.raw.tree tgt.tree old same.parent new₀.limit new₀ q ?_
  intro z p
  refine ⟨same.word _ p,?_⟩
  intro _ t y a
  have nv : z ≠ v := by
    rintro rfl
    exact t.not_visible s pr.spine pr.vis.tree pr.raw.tree host
  exact (same.other _ p nv y).mp a

#print axioms Projection.replace

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
