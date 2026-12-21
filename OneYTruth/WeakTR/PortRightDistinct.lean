import OneYTruth.WeakTR.PortRightStock

/-! Distinct marked hosts have disjoint strings, including when one lies below the other. -/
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

theorem Matches.separate (low : WRel D) (v : D i x) (w : D j y)
    (p : Receipt ht₀ M ι₀ K x a e m) (q : Receipt ht₀ M ι₀ K y b g m')
    (l : mem x y) : Le e y ∨ Le g a := by
  have o := mt₀.visible w
  rcases SetTree.Build.compare _ _ p.limit o with t|t|t
  · exact .inl (.inl t)
  · exact .inl (.inr t)
  have u := mt₀.avoids s low w p (.inl (mt₀.over_base v)) t
  right
  rcases SetTree.Build.compare _ _ q.limit p.begin_ord with r|r|r
  · exact .inl r
  · exact .inr r
  exact (SetTree.irrefl _ (p.fence l u p.within (q.span u r))).elim

theorem Matches.disjoint (low : WRel D) (v : D i x) (w : D j y)
    (p : Receipt ht₀ M ι₀ K x a e m) (q : Receipt ht₀ M ι₀ K y b g m')
    (l : x ≠ y) : Le e b ∨ Le g a := by
  rcases SetTree.Build.compare _ _ (mt₀.visible v) (mt₀.visible w) with t|t|t
  · exact (mt₀.separate s low v w p q t).imp_left (fun h => .inl (h.up q.begin_ord q.bounds.1))
  · exact (l t).elim
  exact (mt₀.separate s low w v q p t).symm.imp_right (fun h => .inl (h.up p.begin_ord p.bounds.1))

omit mt₀
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.apart (low : WRel D) (p : Filed J x a e) (q : Filed J y b g) (l : x ≠ y) :
    Le e b ∨ Le g a := by
  obtain ⟨_,_,v,_,r,_⟩ := bd.stock.ticket p
  obtain ⟨_,_,w,_,t,_⟩ := bd.stock.ticket q
  exact bd.mt.disjoint s low v w r t l

theorem Board.last_mark (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (q : Filed J y b g) (l : x ≠ y) : Le g a := by
  obtain ⟨_,_,_,_,t,_⟩ := bd.stock.ticket q
  exact (bd.apart s low p q l).resolve_left (fun h => opposite t.begin_ord h t.within)

#print axioms Board.last_mark

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
