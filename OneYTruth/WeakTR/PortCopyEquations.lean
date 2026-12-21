import OneYTruth.WeakTR.PortCopyChains

/-! Derive the address equations used in the bridge proof directly from (2). The original real suffix is unchanged. The prefix is renamed in the preceding copy. -/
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

def Copied (f f' g k x v : Obj A) :=
  ∃ w w', lookup f x w ∧ lookup f' v w' ∧ Transport Eq (Image g k) w w'

def Stitched (f f' g k x u v m : Obj A) :=
  ∃ w h h' w' e, lookup f x w ∧ lookup f u h ∧ lookup f' v w' ∧
    Word (zero A) e w ∧ Le m e ∧ Transport Eq (Image g k) h h' ∧ Splice h' w m e w'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem address_copy (m : Transport Eq K f g) :
    Address g i y ↔ ∃ x, Address f i x ∧ K x y := by
  constructor
  · rintro ⟨a,b,h,l⟩
    obtain ⟨_,_,_,z,rfl,rfl,⟨u,x,rfl,e,k⟩|⟨n,e⟩⟩ := m.spec.mp h
    · obtain rfl := (pair_split e).2
      exact ⟨_,⟨_,_,z,l⟩,k⟩
    exact (n _ e.symm).elim
  rintro ⟨x,⟨a,b,h,l⟩,k⟩
  exact ⟨_,_,m.spec.mpr ⟨a,b,_,h,rfl,rfl,.inl ⟨_,_,rfl,rfl,k⟩⟩,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Copied.mirror (h : Copied f f' g k x v) (p : HasWords f d) (q : HasWords f' e) :
    Mirror f f' g k x v := by
  obtain ⟨w,w',r,t,h⟩ := h
  intro i y
  rw [Link.address q t,address_copy h]
  exact exists_congr fun z => and_congr_left' (Link.address p r).symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem address_splice (w : Word (zero A) e g)
    (t : Splice f g m e h) (p : Word (zero A) d f) (l : Le m d) :
    Address h i y ↔ (Le i m ∧ Address f i y) ∨ (mem m i ∧ Address g i y) := by
  rw [Address,t.read p w l]
  constructor
  · exact Or.imp (fun z => ⟨z.1.2,z.2⟩) (fun z => ⟨z.1.1,z.2⟩)
  rintro (⟨q,a,b,r⟩|⟨q,a,b,r⟩)
  · exact .inl ⟨⟨(p.span r).1,q⟩,_,_,r⟩
  exact .inr ⟨⟨q,(w.span r).2⟩,_,_,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Stitched.split (h : Stitched f f' g k x u v m) (p : HasWords f d)
    (q : HasWords f' e) (i₀ : lookup f u w)
    (l : Le m b) (z : ∀ y, Transport Eq (Image g k) w y → Word (zero A) b y) :
    Split f f' g k x u v m := by
  obtain ⟨w₀,h,h',w',e',r,y,t,w₁,n,o,i⟩ := h
  obtain rfl := p.1 _ _ _ i₀ y
  intro j x'
  rw [Link.address q t,address_splice w₁ i (z h' o) l,address_copy o,Link.address p r]
  exact or_congr (and_congr_right' (exists_congr fun _ => and_congr_left' (Link.address p y).symm)) Iff.rfl

#print axioms Stitched.split
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
