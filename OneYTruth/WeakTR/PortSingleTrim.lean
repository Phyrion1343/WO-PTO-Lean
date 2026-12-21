import OneYTruth.WeakTR.PortSingleBatch

/-! Removal and the boundary reset pay for the new mark on the old parent. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (first : AllRed d l₀ reds) (mrk : MarkedBy d l₀ top)
    (at₀ : D v u) (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
include first mrk at₀

omit pos in
theorem Display.single_prune (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂)
    (sh : Prune e p₁ f' l₁ v m p₃ W₁ l₃) (m₁' : MarkedBy u l₂ top)
    (pay : LockedPlay K bound (Diagram e p₁ f' l₁) (Diagram v p₃ W₁ l₃)) :
    PaidSingle op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) (Diagram u p₂ W₀ l₂) := by
  obtain ⟨_,a⟩ := within_columns s homes u
  obtain ⟨_,c⟩ := within_columns s reds u
  have h := cut.display s a c sh dv at₀ (rs.lift_marks s mrk) (rs.lift_marks s m₁') rs.weights
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,⟨(c _).mpr ⟨first.1,cut.pos⟩,fun i n o =>
    (c _).mpr ⟨first.2 _ (dv.raw.tree.ord.1 _ cut.tip.1.1 _ n)
      (o.imp (cut.lab.kind n).mpr (cut.lab.kind n).mpr),n⟩⟩,h,pay⟩

include tip ne

theorem Display.single_erase (q : Erase p₀ f l₀ u z) (mz : BoundedMarks top z) :
    PaidSingle op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
  have vis := dv.visible s rs pos
  have t := dv.audience.bare s vis dv.raw at₀ tip
  have h := fun k => ne ((dv.audience.is_zero vis dv.raw at₀).mp k)
  have tgt := q.frame s dv.raw tip.1.1
  obtain ⟨_,_,_,rfl,a,b,c⟩ := q
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := vis.erase s t.1.1
  exact dv.single_prune s rs first mrk at₀
    ⟨dv.raw,tip,ne,a,b,.inl ⟨rfl,c⟩,Framed.unpack.mp tgt⟩
    ⟨vis,t,h,p,k,.inl ⟨rfl,l⟩,Framed.unpack.mp fr⟩ (BoundedMarks.unpack.mp mz)
    (RunMove.unpack.mpr ⟨fr,vis,.inr ⟨_,t,fun v => h v.2,.inl
      (.inl ⟨_,_,_,rfl,p,k,l⟩)⟩⟩)

theorem Display.single_delta (norm : Ordinary l₀ u) (hit : Link f (tag₁ A) u (zero A))
    (ord : IsOrd m) (q : Delta p₀ f l₀ u m z) (mz : BoundedMarks top z) :
    PaidSingle op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
  have vis := dv.visible s rs pos
  have t := dv.audience.bare s vis dv.raw at₀ tip
  have h := fun k => ne ((dv.audience.is_zero vis dv.raw at₀).mp k)
  have reset : ResetAt (tag₁ A) f' l₁ v := by
    obtain ⟨_,cut⟩ := dv.audience.first (dv.raw.inside _ _ _ tip.1.1 hit)
    obtain rfl := (dv.audience.is_zero vis dv.raw cut).mpr rfl
    have ep : Endpoint b homes tickets u (tag₁ A) (tag₁ A) :=
      (Endpoint.fixed rs.coords.base (first_le rs.coords.base pos)).mpr rfl
    exact .inr ⟨rfl,dv.plain_pay s rs at₀ norm hit ep (first.2 _ tip.1.1 norm),
      dv.plain_link s rs at₀ cut norm hit ep⟩
  have tgt := q.frame s dv.raw tip.1.1
  obtain ⟨_,_,_,rfl,a,b,c⟩ := q
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := vis.delta s t.1.1 m
  exact dv.single_prune s rs first mrk at₀
    ⟨dv.raw,tip,ne,a,b,.inr c,Framed.unpack.mp tgt⟩
    ⟨vis,t,h,p,k,.inr l,Framed.unpack.mp fr⟩ (BoundedMarks.unpack.mp mz)
    (RunMove.unpack.mpr ⟨fr,vis,.inr ⟨_,t,fun v => h v.2,.inl
      (.inr (.inr (.inr ⟨reset,_,ord,_,_,_,rfl,p,k,l⟩)))⟩⟩)

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
