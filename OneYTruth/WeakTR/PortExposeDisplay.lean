import OneYTruth.WeakTR.PortExposeRoot

/-! The shadow of the remainder is the §3 three-solid game at the larger bound. -/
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

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀) (tr₀ : Three bound m w' g' p₁ f' l₁)
    (show₀ : Exposure A k₀ v)
include cfg tr₀ show₀

theorem Exposure.display (src : Frame (slot A (tailSize k₀)) p₀ f l₀) (lt : mem b bound) :
    Display op cost k₀ (lookup v) b bound Θ₀ cap (slot A (tailSize k₀))
      p₀ f l₀ (tag₁ A) (tag₁ A) (zero A) (slot A 3) p₁ f' l₁ := by
  exact ⟨src,cfg.localRows s,cfg.no_tickets _ _ _ _ _,cfg.staff,(tr₀.frame s).tables,
    show₀.audience s cfg tr₀,show₀.links cfg tr₀ _,show₀.sizes cfg tr₀ _,
    show₀.letters cfg tr₀ _ lt,show₀.payload s cfg tr₀ src⟩

omit tr₀ show₀
variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs


theorem Remainder.initial (src : Frame (slot A (tailSize k₀)) p₀ f l₀) :
    ∃ v p₁ f' l₁, Display op cost k₀ (lookup v) b bound Θ₀ cap (slot A (tailSize k₀))
      p₀ f l₀ (tag₁ A) (tag₁ A) (zero A) (slot A 3) p₁ f' l₁ ∧
      ¬Bad (LockedPlay K bound) (Diagram (slot A 3) p₁ f' l₁) := by
  have lt := (rs.ord s).1 _ rs.above _ rs.coords.start
  have hi := (first_le rs.coords.base cfg.pos).up (rs.ord s) lt
  obtain ⟨_,_,_,_,_,_,rfl,tr⟩ := three s (rs.ord s) hi cfg.price
  obtain ⟨_,exp⟩ := codes 0 (exposeAt A k₀) 3
  exact ⟨_,_,_,_,Exposure.display s cfg tr exp src lt,
    static_start_good s rs.book rs.finish.1 ⟨_,_,_,_,_,rfl,tr⟩⟩

#print axioms Remainder.initial

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
