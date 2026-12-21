import OneYTruth.WeakTR.PortReplica

/-! The leaf and empty mark requirements are checked separately at exits. -/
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

variable (rep : Replica D d p₀ f l₀ e p₁ f' l₁)
include rep

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.viaF (m : D i v) (p : ViaF (lookup p₀) l₀ i y) :
    ∃ w, D y w ∧ ViaF (lookup p₁) l₁ v w := by
  obtain ⟨_,l,q⟩ := rep.parent m p.1
  exact ⟨_,l,q,rep.kind l p.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.viaG (m : D i v) (p : ViaG (lookup p₀) l₀ i y) :
    ∃ w, D y w ∧ ViaG (lookup p₁) l₁ v w := by
  obtain ⟨j,h,k,t⟩ := p
  obtain ⟨_,l,q⟩ := rep.parent m h
  obtain ⟨_,l',u⟩ := rep.viaF l t
  exact ⟨_,l',_,q,rep.kind l k,u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.owned (m : D i v) (t : D y w) (p : Owned f i y c) : Owned f' v w c := by
  intro j z
  rw [rep.mirror m]
  constructor
  · rintro ⟨_,q,k⟩
    obtain ⟨l,rfl⟩ := (p _ _).mp q
    exact ⟨l,rep.single k t⟩
  rintro ⟨l,rfl⟩
  exact ⟨_,(p _ _).mpr ⟨l,rfl⟩,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.packet (m : D i v) (p : Packet (lookup p₀) f l₀ i) :
    Packet (lookup p₁) f' l₁ v := by
  obtain ⟨y,c,a,⟨o,_,b,t⟩,l,q⟩ := p
  obtain ⟨w,j,z⟩ : ∃ w, D y w ∧ Belongs (lookup p₁) l₁ v w := by
    rcases a with ⟨k,h⟩|⟨k,h⟩
    · obtain ⟨_,n,r⟩ := rep.viaF m h
      exact ⟨_,n,.inl ⟨rep.kind m k,r⟩⟩
    obtain ⟨_,n,r⟩ := rep.viaG m h
    exact ⟨_,n,.inr ⟨rep.kind m k,r⟩⟩
  exact ⟨_,_,z,⟨o,_,rep.size j b,t⟩,rep.size m l,rep.owned m j q⟩

def SafeExit (d p f l e p' l' i v : Obj A) :=
  Exit (lookup p) d f l i → MarkAt l' v (zero A) ∧ Leaf (lookup p') e v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.point (m : D i v) (p : Point (lookup p₀) d f l₀ i)
    (k : SafeExit d p₀ f l₀ e p₁ l₁ i v) : Point (lookup p₁) e f' l₁ v := by
  rcases p with ⟨a,_,b,r⟩|⟨a,_,b,r⟩|p|p
  · exact .inl ⟨rep.kind m a,_,rep.size m b,r⟩
  · exact .inr (.inl ⟨rep.kind m a,_,rep.size m b,r⟩)
  · exact .inr (.inr (.inl (rep.packet m p)))
  obtain ⟨n,l⟩ := k p
  obtain ⟨t,_,_,c,y,⟨z,h,k,u⟩,o⟩ := p
  obtain ⟨_,j,q⟩ := rep.parent m h
  obtain ⟨_,r,w⟩ := rep.viaG j u
  exact .inr (.inr (.inr ⟨rep.kind m t,n,l,rep.size m c,_,
    ⟨_,q,rep.kind j k,w⟩,rep.owned m r o⟩))

#print axioms Replica.point
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
