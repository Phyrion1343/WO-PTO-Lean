import OneYTruth.WeakTR.PortPullColumns

/-! Chip ownership and exits inside a forest with a possibly attached root. -/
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

variable (src : Tables d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (p₅ : Pull D d p₀ f l₀ e p₁ f' l₁)
include src raw p₅

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.owned (t : D i v) (p : Owned f' v w c) (m : mem (zero A) c) :
    ∃ j, D j w ∧ Owned f i j c := by
  obtain ⟨j,_,q⟩ := (p₅.links src raw t).mp ((p c w).mpr ⟨⟨m,.inr rfl⟩,rfl⟩)
  refine ⟨_,q,?_⟩
  intro a y
  constructor
  · intro l
    obtain ⟨_,_,r,k,u⟩ := p₅.sent src raw l
    obtain rfl := p₅.single t r
    obtain ⟨h,rfl⟩ := (p _ _).mp u
    exact ⟨h,p₅.inj src k q⟩
  rintro ⟨n,rfl⟩
  obtain ⟨_,l,b⟩ := (p₅.links src raw t).mp ((p a w).mpr ⟨n,rfl⟩)
  exact p₅.inj src b q ▸ l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.viaF (t : D i v) (q : D j w) (k : ViaF (lookup p₁) l₁ v w) :
    ViaF (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r⟩ := p₅.down t q k.1 (.inr rfl)
  exact ⟨p₅.inj src r q ▸ h,(p₅.columns src raw).kind q k.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.viaG (t : D i v) (q : D j w) (k : ViaG (lookup p₁) l₁ v w) :
    ViaG (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r,m⟩ := k
  obtain ⟨_,l,b⟩ := p₅.down t q h (.inl
    (raw.tree.back (raw.tree.inside _ _ (p₅.ends t).2 h) m.1))
  exact ⟨_,l,(p₅.columns src raw).kind b r,p₅.viaF src raw b q m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.viaT (t : D i v) (q : D j w) (k : ViaT (lookup p₁) l₁ v w) :
    ViaT (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r,m⟩ := k
  have n := raw.tree.inside _ _ (p₅.ends t).2 h
  have b := m
  obtain ⟨_,a,_,u,_⟩ := b
  have g := (member_ord raw.tree.ord n).1 _ (raw.tree.back n a) _
    (raw.tree.back (raw.tree.inside _ _ n a) u)
  obtain ⟨_,l,b⟩ := p₅.down t q h (.inl g)
  exact ⟨_,l,(p₅.columns src raw).kind b r,p₅.viaG src raw b q m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.point (t : D i v) : Point (lookup p₀) d f l₀ i := by
  have col := p₅.columns src raw
  rcases raw.points _ (p₅.ends t).2 with
      ⟨k,_,p,h⟩|⟨k,_,p,h⟩|⟨y,c,q,⟨o,_,l,r⟩,a,b⟩|⟨k,⟨_,p⟩,n,l,_,r,m⟩
  · exact .inl ⟨col.kind t k,_,p₅.size src t p,h⟩
  · exact .inr (.inl ⟨col.kind t k,_,p₅.size src t p,h⟩)
  · obtain ⟨_,u,w⟩ := p₅.owned src raw t b (Le.up (at_zero (member_ord o r.1)).symm o r.1)
    refine .inr (.inr (.inl ⟨_,_,?_,⟨o,_,p₅.size src u l,r⟩,p₅.size src t a,w⟩))
    exact q.imp (fun z => ⟨col.kind t z.1,p₅.viaF src raw t u z.2⟩)
      (fun z => ⟨col.kind t z.1,p₅.viaG src raw t u z.2⟩)
  obtain ⟨_,u,w⟩ := p₅.owned src raw t m (z_one A)
  refine .inr (.inr (.inr ⟨col.kind t k,⟨_,p₅.label_back src raw t p⟩,?_,
    p₅.size src t l,_,p₅.viaT src raw t u r,w⟩))
  intro j l h
  obtain ⟨_,b⟩ := p₅.all _ l
  exact n _ (p₅.ends b).2 (p₅.up b t h)

#print axioms Pull.point

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
