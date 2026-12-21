import OneYTruth.WeakTR.PortDivisionSpan

/-! Recover the original owner of a copied chip or exit, in its own copy. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
include div₀

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)

theorem Division.pullF (p : Image h k y v) (a : ViaF (lookup p₂) l₂ v w) :
    ∃ z, Image h k z w ∧ ViaF (lookup p₀) l₀ y z := by
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨_,q,t⟩ := (div₀.mirror_parent s p).mp a.1
  exact ⟨_,t,q,(rp.kinds div₀.src div₀.tgt t).mp a.2⟩

theorem Division.pullG (p : Image h k y v) (a : ViaG (lookup p₂) l₂ v w) :
    ∃ z, Image h k z w ∧ ViaG (lookup p₀) l₀ y z := by
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨_,q,l,t⟩ := a
  obtain ⟨_,b,r⟩ := (div₀.mirror_parent s p).mp q
  obtain ⟨_,e,d⟩ := div₀.pullF s r t
  exact ⟨_,e,_,b,(rp.kinds div₀.src div₀.tgt r).mp l,d⟩

theorem Division.pullT (p : Image h k y v) (a : ViaT (lookup p₂) l₂ v w) :
    ∃ z, Image h k z w ∧ ViaT (lookup p₀) l₀ y z := by
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨_,q,l,t⟩ := a
  obtain ⟨_,b,r⟩ := (div₀.mirror_parent s p).mp q
  obtain ⟨_,e,d⟩ := div₀.pullG s r t
  exact ⟨_,e,_,b,(rp.kinds div₀.src div₀.tgt r).mp l,d⟩

theorem Division.pull_chip (p : Image h k y v) (a : Belongs (lookup p₂) l₂ v w) :
    ∃ z, Image h k z w ∧ Belongs (lookup p₀) l₀ y z := by
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  rcases a with ⟨l,t⟩|⟨l,t⟩
  · obtain ⟨_,e,d⟩ := div₀.pullF s p t
    exact ⟨_,e,.inl ⟨(rp.kinds div₀.src div₀.tgt p).mp l,d⟩⟩
  obtain ⟨_,e,d⟩ := div₀.pullG s p t
  exact ⟨_,e,.inr ⟨(rp.kinds div₀.src div₀.tgt p).mp l,d⟩⟩

include rs₀ st

theorem Division.staff : Staff k₀ d' p₂ W₀ l₂ reds' := by
  intro v r
  obtain ⟨_,_,q,b⟩ := (rs₀ _).mp r
  obtain ⟨_,nap,leaf⟩ := st _ b
  obtain ⟨_,_,new⟩ := div₀.end_copy s q nap
  refine ⟨_,new,?_⟩
  rintro i ⟨_,l,h₀,t⟩ j m e
  obtain ⟨_,_,n,a,p⟩ := div₀.map.all s m
  obtain ⟨_,f₀,u⟩ := (div₀.mirror_parent s p).mp e
  obtain ⟨_,w,g₀⟩ := div₀.pullG s u t
  obtain rfl := div₀.map.origin_eq s q w
  have end₀ := div₀.pull_rest s w nap new
  have old := (div₀.rep s n).kinds (a:=chipG A) div₀.src div₀.tgt u
  exact leaf _ ⟨div₀.src.tree.inside _ _ a f₀,(image_strict s div₀.map end₀ u).mpr l,
    old.mp h₀,g₀⟩ _ a f₀

#print axioms Division.staff

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
