import OneYTruth.WeakTR.PortPrunePay
import OneYTruth.WeakTR.PortInsertionEdges

/-! A foreign template cannot add a carrier to a local owner or a child to a working G. -/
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

section
omit [Nonempty N] [Nonempty R]

theorem Insertion.fee (n : mem i u) : DirectG d p₀ l₀ i = DirectG d' p₂ l₂ i := by
  have old := ins.keep s
  funext j a
  apply propext
  constructor
  · rintro ⟨m,r,b⟩
    have ne := Ordinary.off_chip ins.src.data.single call₀
      (show Chip l₀ j from .inr ⟨_,b⟩)
    have l := (ins.tip.1.2 _ m).resolve_right ne
    exact ⟨ins.new l,(old.parent l).mpr r,(old.label l).mpr b⟩
  rintro ⟨_,r,b⟩
  have l := ins.off_old s n r (.inl (.inr ⟨_,b⟩))
  exact ⟨ins.old l,(old.parent l).mp r,(old.label l).mp b⟩

omit s [Nonempty O] in
theorem Insertion.rest (n : mem x u) (p : Rest d p₀ f l₀ x k₀ z) :
    Rest d' p₂ W₀ l₂ x k₀ z :=
  p.install ins.src (p.1.after ins.src ins.tip.1.1 (p.1.cut ins.src call₀) n)
    ins.tip.1.1 ins.sc ins.ed ins.lab ins.wd

include cutr st

omit s [Nonempty O] in
theorem Insertion.recover (r : mem x reds') (p : Rest d' p₂ W₀ l₂ x k₀ z) :
    Rest d p₀ f l₀ x k₀ z := by
  obtain ⟨q,n⟩ := (cutr _).mp r
  obtain ⟨_,k,_⟩ := st _ q
  have t := ins.rest call₀ n k
  obtain rfl := t.1.2.1.end_unique p.1.2.1 (member_ord ins.sc.ord t.1.1)
    (member_ord ins.sc.ord p.1.1)
  exact k

theorem Insertion.staff : Staff k₀ d' p₂ W₀ l₂ reds' := by
  intro x rx
  obtain ⟨r,n⟩ := (cutr _).mp rx
  obtain ⟨z,old,leaf⟩ := st _ r
  have kept := ins.keep s
  refine ⟨_,ins.rest call₀ n old,?_⟩
  rintro i ⟨_,a,⟨_,b⟩,j,p,⟨_,q⟩,h,⟨_,norm⟩⟩ w _ t
  have nj := ins.off_old s n h (.inl (.inl ⟨_,q⟩))
  have ni := ins.off_old s nj p (.inl (.inr ⟨_,b⟩))
  have k := leaf i ⟨ins.old ni,a,⟨_,(kept.label ni).mp b⟩,_,(kept.parent ni).mp p,
    ⟨_,(kept.label nj).mp q⟩,(kept.parent nj).mp h,⟨_,(kept.label n).mp norm⟩⟩
  rw [Encodes.eq ins.ed] at t
  rcases t with ⟨l,p⟩|⟨_,_,⟨_,p⟩|⟨_,_,p⟩⟩
  · exact k _ (ins.old l) p
  · exact k _ ins.tip.1.1 p
  exact (offset_suffix s ins.sc).lower p ni
end

#print axioms Insertion.fee
#print axioms Insertion.staff

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
