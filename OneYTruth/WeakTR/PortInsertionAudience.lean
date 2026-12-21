import OneYTruth.WeakTR.PortInsertionTickets

/-! The audience of the transmitted template consists of all of its columns and the old visible prefix. -/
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

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

variable (call₀ : Ordinary l₀ u) (st : Staff k₀ d p₀ f l₀ reds)
    (cutr : Within reds u reds')
include call₀

variable (sh : Insertion e p₁ f' l₁ v h' m r p₄ W₂ l₄ g' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u) (cuth : Within homes u homes') (tgt : Frame d' p₂ W₀ l₂)
    (ob : IsOrd b) (available : mem u homes → SizeAt f u b)
omit call₀
include sh dv at₀

theorem Insertion.spine : Spine (AppendMap D v g' g) e' p₃ d' p₂ :=
  extend_spine s dv.audience.spine at₀ sh.sc ins.sc ins.tpl.2.2.1.tree.ord sh.src.tree
    (fun _ _ h => (sh.keep s).parent h) (fun _ _ h => (ins.keep s).parent h)
    (fun _ _ _ h => sh.parent s h) (fun _ _ _ h => ins.parent s h)

include call₀ cutr

theorem Insertion.audience :
    Audience k₀ (AppendMap D v g' g) reds' e' p₃ l₃ d' p₂ W₀ l₂ := by
  have sp := ins.spine s sh dv at₀
  have au := dv.audience
  refine ⟨sp,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨i,t⟩
      refine ⟨(sp.ends t).2,?_⟩
      rintro ⟨x,_,r,k,q⟩
      have old := ins.recover call₀ dv.staff cutr r k
      have a := (cutr _).mp r
      have l := old.1.after ins.src ins.tip.1.1 (old.1.cut ins.src call₀) a.2
      rcases t with ⟨_,p⟩|⟨_,_,p⟩
      · exact au.not_asleep p ⟨_,_,a.1,old,q⟩
      exact (offset_suffix s ins.sc).lower p (q.2.up (member_ord ins.src.tree.ord ins.tip.1.1) l)
    rintro ⟨ny,t⟩
    rcases (offset_suffix s ins.sc).cover _ ny with n|⟨_,n⟩
    · have p : ¬Dormant k₀ d p₀ f l₀ reds y := by
        rintro ⟨x,z,h,k,q⟩
        have l := (member_ord ins.src.tree.ord ins.tip.1.1).1 _ n _ q.1
        exact t ⟨_,_,(cutr x).mpr ⟨h,l⟩,ins.rest call₀ l k,q⟩
      obtain ⟨_,l⟩ := (au.showAt _).mpr ⟨ins.old n,p⟩
      exact ⟨_,.inl ⟨(au.spine.lt l at₀).mpr n,l⟩⟩
    obtain ⟨_,r⟩ := sh.sc.total _ (ins.sc.bound n).1
    exact ⟨_,.inr ⟨_,r,n⟩⟩
  rintro i y z (⟨n,r⟩|⟨_,p,q⟩) ⟨_,h₀⟩
  · have l := (au.spine.lt r at₀).mp n
    obtain ⟨_,a⟩ := au.label r (show MarkAt l₀ y z from ⟨_,((ins.keep s).label l).mp h₀⟩)
    exact ⟨_,((sh.keep s).label n).mpr a⟩
  exact ⟨_,(sh.label s p).mp ((ins.label s q).mpr h₀)⟩

#print axioms Insertion.audience

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
