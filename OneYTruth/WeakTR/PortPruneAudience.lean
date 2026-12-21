import OneYTruth.WeakTR.PortPruneTickets

/-! The old visibility test is exact on the surviving prefix. A reset updates the same parent mark. -/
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


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

variable (sh : Prune e p₁ f' l₁ v m p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u)
include cut sh dv at₀

include cutr

omit [Nonempty N] [Nonempty R] in
theorem Prune.audience : Audience k₀ (Short D v) reds' v p₃ l₃ u p₂ W₀ l₂ := by
  have au := dv.audience
  have sp := au.spine.shorter s at₀ sh.src.tree sh.par cut.par
  have vis := au.not_asleep at₀
  refine ⟨sp,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨i,t⟩
      refine ⟨(sp.ends t).2,?_⟩
      rintro ⟨_,_,r,k,q⟩
      exact au.not_asleep t.2 ⟨_,_,((cutr _).mp r).1,cut.rest cutr dv.staff vis r k,q⟩
    rintro ⟨n,t⟩
    have p : ¬Dormant k₀ d p₀ f l₀ reds y := by
      rintro ⟨x,z,h,k,q⟩
      have r := (cutr x).mpr ⟨h,cut.tgt.tree.ord.1 _ n _ q.1⟩
      exact t ⟨_,_,r,cut.survives cutr vis r k,q⟩
    obtain ⟨_,l⟩ := (au.showAt _).mpr ⟨cut.old n,p⟩
    exact ⟨_,(au.spine.lt l at₀).mpr n,l⟩
  intro i y t r k
  have n := (sp.ends r).2
  by_cases p : lookup p₀ u y
  · have e₀ := (au.edge dv.tables at₀ r.2).mp p
    obtain rfl := k.unique cut.tgt.data.single (cut.lab.reset cut.src cut.tip p)
    exact sh.lab.reset sh.src sh.tip e₀
  have a : ¬lookup p₁ v i := fun e => p ((au.edge dv.tables at₀ r.2).mpr e)
  obtain ⟨_,q⟩ := k
  obtain ⟨_,l⟩ := au.label r.2 (show MarkAt l₀ y t from
    ⟨_,(cut.lab.keep cut.src n p).mp q⟩)
  exact ⟨_,(sh.lab.keep sh.src r.1 a).mpr l⟩

#print axioms Prune.audience

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
