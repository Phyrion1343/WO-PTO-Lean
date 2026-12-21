import OneYTruth.WeakTR.PortHeatRedPayment

/-! Section 6.2. The visible pivot of a blue or foreign owner is one above the compressed length of its word. -/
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


structure Pivot (b homes tickets f x r r' i z : Obj A) : Prop where
  size : SizeAt f x i
  old : Register.Later i r
  pos : mem (zero A) i
  coord : Endpoint b homes tickets x i z
  step : Register.Later z r'
  ord : IsOrd r'

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (fire : Firing d p₀ f l₀ u x r) (cut : D x' x) (last₀ : D v u)
    (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
include dv fire nr

omit nr in
include bank₀ in
theorem Display.pivot_exists : ∃ r' i z, Pivot b homes tickets f x r r' i z := by
  obtain ⟨_,sz,pos⟩ := (dv.raw.points _ (dv.raw.inside r _ _ fire.1.1.1 (fire.payment dv.raw))).positive
  obtain ⟨_,_,old,l⟩ := fire.2.2.1
  obtain rfl := old.unique dv.raw.words sz
  have p := SizeAt.place sz ⟨pos,.inr rfl⟩
  obtain ⟨_,t⟩ := dv.bill.endpoint dv.raw bank₀ p
  obtain ⟨_,o,u⟩ := ordinal_next (t.ord dv.raw dv.bill bank₀ (.inl p))
  exact ⟨_,_,_,sz,l,pos,t,u,o⟩

omit dv fire nr s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pivot.away (p : Pivot b homes tickets f x r r' i₀ z₀) (foreign : ¬mem x homes)
    (o : IsOrd r) : r' = r := by
  obtain rfl := (Endpoint.away foreign).mp p.coord
  exact later_same p.step p.old p.ord o

omit fire nr s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Display.read_owner (t : D i y) (w : D j z)
    (o : Belongs (lookup p₀) l₀ y z) (notRed : ¬mem z reds) :
    Belongs (lookup p₁) l₁ i j := by
  rcases o with ⟨k,t₀⟩|⟨k,t₀⟩
  · exact .inl ⟨((dv.payload.1 t w (.inl ⟨k,t₀⟩) k).2 notRed).1,
      (dv.audience.edge dv.tables t w).mp t₀.1,dv.sizes.normal w t₀.2 notRed⟩
  exact .inr ⟨((dv.payload.1 t w (.inr ⟨k,t₀⟩) k).2 notRed).1,
    dv.payload.viaG dv.tables dv.audience dv.sizes t w t₀ notRed⟩

include cut pivot in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Display.pivot_height : HeightAt f' x' r' := by
  obtain ⟨_,bl,fr⟩ := dv.sizes cut fire.root.1
  refine ⟨pivot.ord,_,?_,pivot.step⟩
  rcases pivot.coord with ⟨h,t⟩|⟨n,e⟩
  · exact (bl ⟨h,nr⟩).2 _ _ pivot.size t
  exact e.symm ▸ (fr n).2 _ pivot.size

theorem Display.cone_clean (n : mem y d) (cy : Cone f l₀ r x y) : ¬mem y reds := by
  intro ry
  have h := (dv.rows.at_heat s dv.raw n cy fire.2.2.1).mp (dv.rows.1 _ ry)
  exact nr (dv.rows.red_end s dv.raw ry ⟨cy.2,fire.2.2.1⟩
    ((dv.rows.2.1 _ h).2.1.tall dv.raw.words fire.2.2.1))

#print axioms Display.pivot_height

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
