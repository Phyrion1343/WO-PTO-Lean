import OneYTruth.WeakTR.PortMirror

/-! The real chips and exits of an isolated forest still have their actual internal N owners. -/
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
    (p₅ : Mirrored D t b u d p₀ f l₀ e p₁ f' l₁)
include p₅

include src raw
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.label_back (t : D i v) (h : lookup l₁ v z) : lookup l₀ i z := by
  obtain ⟨_,q⟩ := (src.data.2 _ (p₅.ends t).1).exists
  exact raw.data.single (p₅.label t q) h ▸ q

variable (under : ∀ i v, D i v → ¬Le v u)
    (root₀ : ¬Kind l₁ (zero A) (normal A))
include under

omit src raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.down (t : D i v) (q : D j w) (h : lookup p₁ v r)
    (l : Le w r) : ∃ k, lookup p₀ i k ∧ D k r := by
  rcases (p₅.parent t).mp h with ⟨_,rfl⟩|k
  · exact (under _ _ q l).elim
  exact k

omit under in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.owned (t : D i v) (p : Owned f' v w c) (m : mem (zero A) c)
    (ne : w ≠ zero A) :
    ∃ j, D j w ∧ Owned f i j c := by
  obtain ⟨j,_,q⟩ := p₅.back src t ((p c w).mpr ⟨⟨m,.inr rfl⟩,rfl⟩) ne
  refine ⟨_,q,?_⟩
  intro a y
  constructor
  · intro l
    obtain ⟨_,_,r,k,u⟩ := p₅.sent src raw l
    obtain rfl := p₅.single t r
    obtain ⟨h,rfl⟩ := (p _ _).mp u
    exact ⟨h,p₅.inj src k q⟩
  rintro ⟨n,rfl⟩
  obtain ⟨_,l,b⟩ := p₅.back src t ((p a w).mpr ⟨n,rfl⟩) ne
  exact p₅.inj src b q ▸ l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.viaF (t : D i v) (q : D j w) (k : ViaF (lookup p₁) l₁ v w) :
    ViaF (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r⟩ := p₅.down under t q k.1 (.inr rfl)
  exact ⟨p₅.inj src r q ▸ h,p₅.kind src raw q k.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.viaG (t : D i v) (q : D j w) (k : ViaG (lookup p₁) l₁ v w) :
    ViaG (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r,m⟩ := k
  obtain ⟨_,l,b⟩ := p₅.down under t q h (.inl
    (raw.tree.back (raw.tree.inside _ _ (p₅.ends t).2 h) m.1))
  exact ⟨_,l,p₅.kind src raw b r,p₅.viaF src raw under b q m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.viaT (t : D i v) (q : D j w) (k : ViaT (lookup p₁) l₁ v w) :
    ViaT (lookup p₀) l₀ i j := by
  obtain ⟨_,h,r,m⟩ := k
  have n := raw.tree.inside _ _ (p₅.ends t).2 h
  have b := m
  obtain ⟨_,a,_,u,_⟩ := b
  have g := (member_ord raw.tree.ord n).1 _ (raw.tree.back n a) _
    (raw.tree.back (raw.tree.inside _ _ n a) u)
  obtain ⟨_,l,b⟩ := p₅.down under t q h (.inl g)
  exact ⟨_,l,p₅.kind src raw b r,p₅.viaG src raw under b q m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
include root₀ in
theorem Mirrored.point (t : D i v) : Point (lookup p₀) d f l₀ i := by
  rcases raw.points _ (p₅.ends t).2 with
      ⟨k,_,p,h⟩|⟨k,_,p,h⟩|⟨y,c,q,⟨o,_,l,r⟩,a,b⟩|⟨k,⟨_,p⟩,n,l,_,r,m⟩
  · exact .inl ⟨p₅.kind src raw t k,_,p₅.size src t p,h⟩
  · exact .inr (.inl ⟨p₅.kind src raw t k,_,p₅.size src t p,h⟩)
  · obtain ⟨_,u,w⟩ := p₅.owned src raw t b (Le.up (at_zero (member_ord o r.1)).symm o r.1)
      (fun e => root₀ (e ▸ q.owner))
    refine .inr (.inr (.inl ⟨_,_,?_,⟨o,_,p₅.size src u l,r⟩,p₅.size src t a,w⟩))
    exact q.imp (fun z => ⟨p₅.kind src raw t z.1,p₅.viaF src raw under t u z.2⟩)
      (fun z => ⟨p₅.kind src raw t z.1,p₅.viaG src raw under t u z.2⟩)
  obtain ⟨_,u,w⟩ := p₅.owned src raw t m (z_one A) (fun e => root₀ (e ▸ r.owner))
  refine .inr (.inr (.inr ⟨p₅.kind src raw t k,⟨_,p₅.label_back src raw t p⟩,?_,
    p₅.size src t l,_,p₅.viaT src raw under t u r,w⟩))
  intro j l h
  obtain ⟨_,b⟩ := p₅.all _ l
  exact n _ (p₅.ends b).2 (p₅.up b t h)

#print axioms Mirrored.point

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
