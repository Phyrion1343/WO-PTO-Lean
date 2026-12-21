import OneYTruth.WeakTR.PortRightTailMove

/-! An inner step of an exposed gate string gives the legal one-copy mark split with no change to the visible rows. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.stay (ex : Exposed d p₀ l₀ x m) (l : mem m' m)
    (fr : Frozen ht₀ M ι₀ ι₁ u') (bound : ∀ i j, D i j → mem j u') :
    ∃ l', RightMove (Diagram d p₀ f l₀) (Diagram d p₀ f l') ∧
      Matches ht₀ M ι₁ D d p₀ f l' ∧ MarkAt l' x m' ∧
      ∀ i v, i ≠ x → MarkAt l₀ i v → MarkAt l' i v := by
  obtain ⟨l',e,h,g⟩ := single_split s mt₀.frm ex l
  have same : ∀ i t, mem i d → Kind l₀ i t → Kind l' i t := by
    rintro i t p ⟨b,k⟩
    by_cases w : i = x
    · exact ⟨m',e.get.mpr ⟨p,_,_,k,.inl ⟨w,rfl⟩⟩⟩
    exact ⟨_,e.get.mpr ⟨p,_,_,k,.inr ⟨w,rfl⟩⟩⟩
  obtain ⟨t,n⟩ := ex.2.1
  refine ⟨_,⟨Framed.unpack.mpr h,_,_,_,_,rfl,mt₀.frm,.inl ⟨_,_,_,fun _ => rfl,g⟩⟩,
    ⟨h,mt₀.single,?_,mt₀.all,mt₀.order,?_,?_⟩,
    ⟨_,e.get.mpr ⟨ex.inside mt₀.frm,_,_,n,.inl ⟨rfl,rfl⟩⟩⟩,?_⟩
  · intro i a p
    exact ⟨(mt₀.ends p).1,(mt₀.ends p).2.1,fr.kept (bound _ _ p)⟩
  · intro i a b p
    exact (fr.leg (bound _ _ p)).symm.trans (mt₀.bottom p)
  · intro i a p
    obtain ⟨_,_,_,_,z,b,l,t,v,q⟩ := mt₀.rows p
    have lab := fun y => same i y (mt₀.ends p).1
    refine ⟨_,_,_,_,z,b,l,fr.stats (bound _ _ p) t,?_,?_⟩
    · exact v.imp (fun p => ⟨p.1.imp (lab _) (lab _),p.2⟩)
        (fun p => ⟨Or.imp (lab _) (lab _) p.1,p.2⟩)
    intro r y u
    rcases q _ _ u with ⟨i,j,k,c⟩|⟨_,_,rfl,w,c⟩
    · exact .inl ⟨i,j,k,(fr.leg (bound _ _ p)).mp c⟩
    exact .inr ⟨_,_,rfl,w,(fr.leg (bound _ _ p)).mp c⟩
  rintro i v ne ⟨_,t⟩
  exact ⟨_,e.get.mpr ⟨mt₀.frm.data.domain t,_,_,t,.inr ⟨ne,rfl⟩⟩⟩
#print axioms Matches.stay

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
