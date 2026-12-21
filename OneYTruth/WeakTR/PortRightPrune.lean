import OneYTruth.WeakTR.PortRightDelivery

/-! The cut of an exposed move cannot run through an older tail. Removing a visible last column needs no change in the table. -/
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
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.safe_cut (low : WRel D) (cut : D x x')
    (free : ∀ i, Trace (lookup p₀) x i → i ≠ x → MarkAt l₀ i (zero A))
    (p : Filed J y a e) (l : mem y x') : Le e x' := by
  obtain ⟨i,m,v,g,t,_⟩ := bd.stock.ticket p
  rcases SetTree.Build.compare _ _ t.limit (bd.mt.visible cut) with q|q|q
  · exact .inl q
  · exact .inr q
  have k := (bd.mt.ground_iff s low v cut).mpr (t.span l q)
  have ne : i ≠ x := fun r => SetTree.irrefl _ (r ▸ (bd.mt.order v cut).mpr l)
  obtain rfl := g.unique bd.mt.frm.data.single (free _ k ne)
  exact (SetTree.irrefl _ t.cost.2).elim

theorem Board.prune (low : WRel D) (last : D u u')
    (tip : Register.Later u' (width ht₀ A M ι₀)) :
    Stock ht₀ M ι₀ K (Trim D u) J l₀ u' := by
  have t := bd.clean s low last tip
  refine ⟨bd.stock.single,?_,fun h => bd.stock.charge h.2,?_⟩
  · intro y z k
    obtain ⟨a,e,i,m,rfl,v,h,r,_⟩ := bd.stock.read k
    have l : mem i u := by
      rcases t.1.2 _ (bd.mt.ends v).1 with l|rfl
      · exact l
      obtain rfl := h.unique bd.mt.frm.data.single t.empty
      exact (SetTree.irrefl _ r.cost.2).elim
    exact ⟨_,_,_,_,rfl,⟨l,v⟩,h,r,bd.safe_cut s low last (fun _ t' _ => t.2 _ t') k
      ((bd.mt.order v last).mp l)⟩
  intro y l n
  rcases bd.stock.cover l ((numeral_ord _ _).1 _ tip.1 _ n) with ⟨i,h⟩|h
  · exact .inl ⟨_,(bd.mt.order h last).mpr n,h⟩
  exact .inr h

#print axioms Board.prune

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
