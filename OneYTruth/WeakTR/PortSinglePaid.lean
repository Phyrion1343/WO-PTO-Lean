import OneYTruth.WeakTR.PortSingleCold

/-! Realize an ordinary positive payment with a finite tight list and transport its labels. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.paid (low : WRel D) (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (last : D u u') (cut : D x x') (t₀ : Bare d p₀ l₀ u)
    (ne : u ≠ zero A) (can : Ordinary l₀ u) (row : Boundary s₀ r)
    (open₀ : ¬(x = zero A ∧ r = tag₁ A)) (hit : Link f r u x)
    (mv : Motion ht₀ M ι₀ ι₁ (zero A) s₀ x' u' c) (pos : mem (zero A) c) :
    ∃ g g' z, SingleMove (Diagram d p₀ f l₀) z ∧
      NextMatch ht₀ M ι₁ (Twin D g g') z ∧
      ∃ b b' e e' h h', AddressMap x u c b g e h ∧ AddressMap x' u' c b' g' e' h' ∧
        ∃ q W l, z = Diagram e q W l ∧ Labels l₀ g e l := by
  have fr : mem r (omega A) := by
    obtain ⟨_,_,_,z,w,h,_⟩ := mt₀.rows last
    obtain ⟨_,_,rfl,_⟩ := h
    exact (link_place hit).span mt₀.frm.words ⟨_,z,w⟩ |>.2.up (omega_ord _) (full _ _)
  obtain ⟨t,lst,tight⟩ := tight_list s mt₀.frm hit fr mv.small
  obtain ⟨_,_,_,_,_,_,_,sm,ed,wd,lab,frm⟩ := mt₀.frm.pay s cl nums hit lst
  obtain ⟨_,_,_,lg⟩ := layout s mv.old mv.small ((mt₀.order cut last).mp sm.first)
  obtain ⟨_,lg'⟩ := lg.addresses s
  have jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (zero A) s₀
      _ _ _ _ _ _ _ _ := ⟨mt₀,low,cut,last,mv,sm,lg'⟩
  have pay : OrdinaryCopy d p₀ f l₀ u x r c t _ _ _ _ _ _ _ :=
    ⟨⟨mt₀.frm,t₀,mt₀.frm.targets.target hit,mt₀.frm.path _ _ _ hit,sm,ed,
        .inr (.inl ⟨_,wd⟩),lab,frm⟩,hit,lst,wd⟩
  refine ⟨_,_,_,?_,⟨_,_,_,_,rfl,jt.cold_match s pay tight row open₀⟩,_,_,_,_,_,_,sm,lg',_,_,_,rfl,lab⟩
  exact ⟨Framed.unpack.mpr frm,_,_,_,_,rfl,mt₀.frm,.inr ⟨_,t₀,ne,
    .inr (.inl ⟨_,_,_,_,can,hit,open₀,pos,lst,_,_,_,_,_,lst,
      (packed_iff s).mpr sm,_,_,_,rfl,ed,wd,lab⟩)⟩⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
