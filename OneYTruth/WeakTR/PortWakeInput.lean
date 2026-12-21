import OneYTruth.WeakTR.PortWakeDisplay

/-! A non-initial red owner at the boundary can pay at the first padding position. -/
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

theorem Display.visible : Frame e p₁ f' l₁ :=
  dv.frame s rs.coords rs.tickets (rs.ord s) rs.above pos

theorem Display.input (t : D u x) (red : mem x reds) (link : Link f (tag₁ A) x y) :
    ∃ h i j v, lookup f' u h ∧ Kind l₁ u (solid A) ∧ Link f' (tag₁ A) u v ∧
      Word (zero A) bound h ∧ mem (zero A) j ∧ mem j cap ∧
      (∀ r, Span j bound r → AtPos h r (star A)) ∧ SizeAt f x i ∧ Coord b tickets x i j := by
  have loc := dv.rows.1 _ red
  obtain ⟨_,p,_⟩ := dv.rows.2.1 _ loc
  have ord : Ordinary l₀ x := .inl p.1
  obtain ⟨k,_,look,w⟩ := (dv.sizes t ord).1 red
  obtain ⟨i,_,sz,_⟩ := p.2.1
  have l := p.length_le dv.raw.words sz
  have oi : IsOrd i := by obtain ⟨_,_,h⟩ := sz; exact h.finish
  have m := SizeAt.place sz (show Span (zero A) i i from ⟨l.down oi pos,.inr rfl⟩)
  obtain ⟨j,q⟩ := dv.bill.1.coord loc m rs.coords.base oi
  have em := dv.bill.1.embedding s dv.raw rs.coords rs.tickets loc sz q
  have h : Le b j := em.bound l ⟨l,.inl ⟨.inr rfl,rfl⟩⟩
  obtain ⟨_,old,_⟩ := show ∃ v, lookup f x v ∧ Address v (tag₁ A) y from link
  have au := dv.audience
  obtain ⟨_,p₀'⟩ := au.spine.ancestor s dv.tables.tree dv.raw.tree t (dv.raw.path _ _ _ link)
  exact ⟨_,_,_,_,look,k,(dv.links t ord).mpr
    ⟨_,_,link,(Position.fixed rs.coords.base (first_le rs.coords.base pos)).mpr rfl,p₀'.1⟩,
    w,h.down em.finish pos,dv.bill.1.boundary rs.coords loc m q,
    (dv.letters t ord look old).2.1 red _ _ sz q,sz,q⟩

#print axioms Display.input

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
