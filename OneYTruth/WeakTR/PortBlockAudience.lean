import OneYTruth.WeakTR.PortBlockOwners

/-! The new visible columns are exactly the matched copies of the old ones. -/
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


variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sm : AddressMap x' v c b' g' e' h') (ed' : Forest.Edges p₁ g' x' v p₃) (lab' : Labels l₁ g' e' l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (seen : Frame e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)

include hs₀ ts₀ in
omit [Nonempty R] in
theorem BlockCopy.position (p : Image h k y w) :
    Position b homes' tickets' w i j ↔ Position b homes tickets y i j := by
  unfold Position
  rw [hs₀.at_image s cp.map p,ts₀.fiber p]

include sm dv seen cut last₀

include rs₀ ed' lab' in
theorem BlockCopy.audience :
    Audience k₀ (Twin D g' g) reds' e' p₃ l₃ d' p₂ W₀ l₂ := by
  have sp := dv.audience.spine
  have win := sp.block seen.tree.ord cut last₀
  have ok := dv.audience.not_asleep last₀
  refine ⟨Twin.bottom s sm cp.map win sp seen.tree last₀ ed' cp.ed,?_,?_⟩
  · intro w
    constructor
    · rintro ⟨_,_,_,_,_,p,q⟩
      exact ⟨(cp.map.pos.onto _).mpr ⟨_,p⟩,fun r => dv.audience.not_asleep q
        ((cp.asleep s rs₀ dv.staff ok (cp.map.origin s p)).mp r)⟩
    rintro ⟨n,q⟩
    obtain ⟨_,y,k,l,p⟩ := cp.map.all s n
    obtain ⟨_,a⟩ := (dv.audience.showAt _).mpr
      ⟨cp.old l,fun t => q ((cp.asleep s rs₀ dv.staff ok p).mpr t)⟩
    obtain ⟨_,r⟩ := sm.full k ((sp.lt a last₀).mpr l)
    exact ⟨_,Twin.copy s sm cp.map win a r p⟩
  rintro _ _ _ ⟨_,_,_,l,r,q⟩ m
  exact (mark_image s sm lab' (sm.origin s l)).mpr
    (dv.audience.label q ((mark_image s cp.map cp.lab (cp.map.origin s r)).mp m))

#print axioms BlockCopy.audience

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
