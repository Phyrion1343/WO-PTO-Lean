import OneYTruth.WeakTR.EdgePatch

/-! One preparation preserves the maximal label, followed by a proper trim that decreases it. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

structure Position (T : Obj A → Obj A → Obj A → Prop) (u : Obj A) : Prop where
  ord : IsOrd u
  trace : Trace T u

structure Prepared (T I : Obj A → Obj A → Obj A → Prop) (u v₀ : Obj A) : Prop where
  start : Position T u
  stop : Position I v₀
  succ : ∃ n, u = num A (A.raw.S n)
  data : ∃ b c P₀, T b c u ∧ Shift c u v₀ P₀ ∧
    ∀ a x y, I a x y → Recovered T b c u v₀ P₀ a x y

def Witness (s : Source.Model true B) (T : Obj A → Obj A → Obj A → Prop)
    (u w : Obj A) := ∃ F, Draws s T u F ∧ F u = w

theorem Prepared.pass (p : Prepared T I u v₀) (w₀ : Witness s T u w) :
    Witness s I v₀ w := by
  obtain ⟨n,h⟩ := p.succ
  obtain ⟨b,c,P₀,k,r,m⟩ := p.data
  obtain ⟨F,d,rfl⟩ := w₀
  obtain ⟨G,q⟩ := cut s n d.1.defn h d.1.inc d.1.ord (d.2 _ _ _ k)
  exact ⟨_,r.lift s p.start.ord (p.start.trace _ _ _ k).2.1 q
    p.start.trace d k p.stop.trace m,r.endAt⟩

structure Trim (T I : Obj A → Obj A → Obj A → Prop) (u v₀ : Obj A) : Prop where
  start : Position T u
  stop : Position I v₀
  less : mem v₀ u
  keeps : ∀ a x y, I a x y → T a x y

theorem Trim.decrease (p : Trim T I u v₀) (w₀ : Witness s T u w) :
    ∃ z, Witness s I v₀ z ∧ mem z w := by
  obtain ⟨F,d,rfl⟩ := w₀
  refine ⟨F v₀,⟨F,⟨⟨d.1.defn,d.1.ordAt (.inl p.less),?_⟩,?_⟩,rfl⟩,
    d.1.inc _ _ p.less (.inr rfl)⟩
  · intro x y m t
    exact d.1.inc _ _ m (Through.trans t (.inl p.less) p.start.ord)
  exact fun a x y h => d.2 _ _ _ (p.keeps a x y h)

#print axioms Prepared.pass
#print axioms Trim.decrease
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
