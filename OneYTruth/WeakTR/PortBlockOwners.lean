import OneYTruth.WeakTR.PortBlockSpan

/-! Chips keep their original owner and no new child can wake a working G. -/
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


variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)
    (vis : ¬Dormant k₀ d p₀ f l₀ reds u)


omit [Nonempty R] in
theorem BlockCopy.kind (p : Image g k y v) : Kind l₂ v z ↔ Kind l₀ y z :=
  kind_image s cp.map cp.lab (cp.map.origin s p)

omit [Nonempty R] in
theorem BlockCopy.ordinary (p : Image g k y v) : Ordinary l₂ v ↔ Ordinary l₀ y :=
  or_congr (cp.kind s p) (cp.kind s p)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockCopy.pull (p : Image g k y v) (ne : y ≠ x) (a : lookup p₂ v w) :
    ∃ z, Image g k z w ∧ lookup p₀ y z := by
  rw [Encodes.eq cp.ed] at a
  obtain ⟨_,_,q,t⟩ := a
  obtain ⟨rfl,rfl⟩ := pair_split (cp.map.pos.injective cp.map.order p q)
  obtain ⟨_,_,e,r⟩ := t.resolve_right (fun a => ne a.1)
  exact ⟨_,r,e⟩

omit [Nonempty R] in
theorem BlockCopy.pullF (p : Image g k y v) (l : Kind l₂ v (chipF A)) (a : ViaF (lookup p₂) l₂ v w) :
    ∃ z, Image g k z w ∧ ViaF (lookup p₀) l₀ y z := by
  obtain ⟨_,t,q⟩ := cp.pull p (cp.root.off_chip cp.src.data.single (.inl ((cp.kind s p).mp l))) a.1
  exact ⟨_,t,q,(cp.kind s t).mp a.2⟩

omit [Nonempty R] in
theorem BlockCopy.pullG (p : Image g k y v) (l₀' : Kind l₂ v (chipG A)) (a : ViaG (lookup p₂) l₂ v w) :
    ∃ z, Image g k z w ∧ ViaG (lookup p₀) l₀ y z := by
  obtain ⟨_,q,l,t⟩ := a
  obtain ⟨_,r,b⟩ := cp.pull p (cp.root.off_chip cp.src.data.single (.inr ((cp.kind s p).mp l₀'))) q
  obtain ⟨_,e,d⟩ := cp.pullF s r l t
  exact ⟨_,e,_,b,(cp.kind s r).mp l,d⟩

omit [Nonempty R] in
theorem BlockCopy.pullT (p : Image g k y v) (l₀' : Kind l₂ v (exitT A)) (a : ViaT (lookup p₂) l₂ v w) :
    ∃ z, Image g k z w ∧ ViaT (lookup p₀) l₀ y z := by
  obtain ⟨_,q,l,t⟩ := a
  obtain ⟨_,r,b⟩ := cp.pull p (cp.root.off_exit cp.src.data.single ((cp.kind s p).mp l₀')) q
  obtain ⟨_,e,d⟩ := cp.pullG s r l t
  exact ⟨_,e,_,b,(cp.kind s r).mp l,d⟩

omit [Nonempty R] in
theorem BlockCopy.pull_chip (p : Image g k y v) (a : Belongs (lookup p₂) l₂ v w) :
    ∃ z, Image g k z w ∧ Belongs (lookup p₀) l₀ y z := by
  rcases a with ⟨l,t⟩|⟨l,t⟩
  · obtain ⟨_,e,d⟩ := cp.pullF s p l t
    exact ⟨_,e,.inl ⟨(cp.kind s p).mp l,d⟩⟩
  obtain ⟨_,e,d⟩ := cp.pullG s p l t
  exact ⟨_,e,.inr ⟨(cp.kind s p).mp l,d⟩⟩

include rs₀ st vis in
theorem BlockCopy.staff : Staff k₀ d' p₂ W₀ l₂ reds' := by
  intro v r
  obtain ⟨_,_,q,b⟩ := (rs₀ _).mp r
  obtain ⟨_,nap,leaf⟩ := st _ b
  have nz := cp.below vis q b nap
  obtain ⟨_,_,new⟩ := cp.end_copy s q nap nz
  refine ⟨_,new,?_⟩
  rintro i ⟨mi,l,h₀,t⟩ j m e
  obtain ⟨_,y,_,a,p⟩ := cp.map.all s mi
  obtain ⟨_,t₀,_⟩ := cp.map.canonical s p
  obtain ⟨_,w,g₀⟩ := cp.pullG s t₀ h₀ t
  have wh := cp.map.origin s w
  obtain rfl := cp.map.origin_eq s q wh
  have end₀ := cp.pull_rest s wh nap nz new
  have work : WorkingG d p₀ l₀ _ _ y :=
    ⟨cp.old a,(image_strict s cp.map end₀ (cp.map.origin s t₀)).mpr l,(cp.kind s t₀).mp h₀,g₀⟩
  rcases parent_source s cp.map (.inr ⟨cp.ed,cp.lab⟩) e with ⟨_,_,_,h,f₀,r⟩|⟨_,_,f₀,r⟩
  · obtain rfl := cp.map.origin_eq s p r
    exact leaf _ work _ (cp.old (cp.map.coordinates h).2.1) f₀
  obtain rfl := cp.map.origin_eq s p (cp.map.origin s r)
  exact leaf _ work _ cp.tip.1.1 f₀

#print axioms BlockCopy.staff

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
