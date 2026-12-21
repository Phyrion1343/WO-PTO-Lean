import OneYTruth.WeakTR.PortEndpointOrder

/-! Equation (13) at the payer, with no assumption that the visible length is a successor. -/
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

variable (at₀ : D v u) (root : D x' x) (pay : CanPay f l₀ u j) (hit : Link f j u x)
    (end₀ : Endpoint b homes tickets u j j')
include at₀ root pay hit end₀

omit pos root in
theorem Display.end_pay : CanPay f' l₁ v j' := by
  rcases pay with pay|⟨k,rfl⟩
  · left
    have a := pay.imp And.left And.left
    have m := link_place hit
    obtain ⟨red,blue,away⟩ := dv.sizes at₀ a
    by_cases h : mem u homes
    · have r := (Endpoint.local_iff h).mp end₀
      by_cases b₀ : mem u reds
      · have p := (end₀.position dv.bill rs.coords rs.tickets m)
        have z := (Position.local_iff h).mp p
        exact .inr ⟨(red b₀).1,_,(red b₀).2,
          z.pos s dv.raw dv.bill.1 rs.coords rs.tickets h m,
          .inl ((rs.ord s).1 _ rs.above _ (dv.bill.1.boundary rs.coords h m r))⟩
      obtain ⟨kind,w⟩ := blue ⟨h,b₀⟩
      rcases pay with ⟨_,l⟩|⟨k,_⟩
      · exact .inl ⟨kind,w _ _ l r⟩
      exact (tag₀₁ A (pair_split ((dv.rows.2.1 _ h).2.1.1.unique dv.raw.data.single k)).2).elim
    obtain rfl := (Endpoint.away h).mp end₀
    obtain ⟨lab,z⟩ := away h
    rcases pay with ⟨k,r⟩|⟨k,_,r,t⟩
    · exact .inl ⟨lab _ k,z _ r⟩
    exact .inr ⟨lab _ k,_,z _ r,t⟩
  have no : ¬mem u homes := fun t => Ordinary.off_exit dv.raw.data.single
    (.inl (dv.rows.2.1 _ t).2.1.1) k rfl
  obtain rfl := (Endpoint.away no).mp end₀
  obtain ⟨_,_,a,_⟩ := dv.exit at₀ k hit
  exact .inr ⟨a,rfl⟩

omit pos in
theorem Display.end_link : Link f' j' v x' := by
  rcases pay with pay|⟨k,rfl⟩
  · exact (dv.links at₀ (pay.imp And.left And.left)).mpr
      ⟨_,_,hit,end₀.position dv.bill rs.coords rs.tickets (link_place hit),root⟩
  have no : ¬mem u homes := fun t => Ordinary.off_exit dv.raw.data.single
    (.inl (dv.rows.2.1 _ t).2.1.1) k rfl
  obtain rfl := (Endpoint.away no).mp end₀
  obtain ⟨_,a,_,p⟩ := dv.exit at₀ k hit
  obtain rfl := dv.audience.spine.inj dv.tables.tree.ord a root
  exact p

omit pay at₀ root in
theorem Display.at_one : j' = tag₁ A ↔ j = tag₁ A := by
  have l := first_le rs.coords.base pos
  have h : Endpoint b homes tickets u (tag₁ A) (tag₁ A) :=
    (Endpoint.fixed rs.coords.base l).mpr rfl
  constructor
  · intro p
    obtain ⟨z,o⟩ := hit.pos dv.raw.words
    rcases first_le o z with n|n
    · have w := h.strict s dv.raw dv.bill rs.coords rs.tickets (link_place hit) end₀ n
      exact (SetTree.irrefl _ (p ▸ w)).elim
    exact n.symm
  rintro rfl
  exact (Endpoint.fixed rs.coords.base l).mp end₀

#print axioms Display.end_pay
#print axioms Display.end_link
#print axioms Display.at_one

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
