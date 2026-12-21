import OneYTruth.WeakTR.PortHeatPivot

/-! No high edge enters the visible cone from outside. The shared initial segment ends precisely at the owner's compressed length. -/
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

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (fire : Firing d p₀ f l₀ u x r) (cut : D x' x) (last₀ : D v u)
    (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
include dv fire nr

include pivot bank₀ next₀
omit nr next₀ in
theorem Display.border_coord (n : mem y d) (cy : Cone f l₀ r x y) :
    HasPlace f i₀ y ∧ Endpoint b homes tickets y i₀ z₀ := by
  have px := SizeAt.place pivot.size ⟨pivot.pos,.inr rfl⟩
  have oy : HasPlace f i₀ y := by
    by_cases eq : y = x
    · exact eq.symm ▸ px
    obtain ⟨_,l,_⟩ := Interior.at_base s dv.raw ⟨cy,eq⟩ n
    exact (link_place l).earlier dv.raw.words (.inl pivot.old.1) pivot.pos
  refine ⟨oy,?_⟩
  have eq := dv.rows.at_heat s dv.raw n cy fire.2.2.1
  rcases pivot.coord with ⟨hx,p⟩|⟨h,q⟩
  · have hy := eq.mpr hx
    obtain ⟨_,q⟩ := dv.bill.1.coord hy oy bank₀.base (oy.ord dv.raw.words)
    have a := dv.bill.align s dv.raw dv.rows hy cy.2 fire.2.2.1.1 (.inl pivot.old.1) px q
    exact .inl ⟨hy,dv.bill.1.single hx px bank₀.base a p ▸ q⟩
  exact .inr ⟨fun v => h (eq.mp v),q⟩

omit nr in
theorem Display.prefix_row (n : mem y d) (cy : Cone f l₀ r x y)
    (pl : HasPlace f i y) (pos : Position b homes tickets y i j) :
    mem j r' ↔ mem i r := by
  obtain ⟨m,q⟩ := dv.border_coord s fire pivot bank₀ n cy
  have e := q.prefix s dv.raw dv.bill bank₀ next₀ pl (.inl m) pos
  exact ⟨fun h => Le.up (e.mp (pivot.step.2 _ h)) fire.2.2.1.1 pivot.old.1,
    fun h => Le.up (e.mpr (pivot.old.2 _ h)) pivot.ord pivot.step.1⟩

omit nr in
theorem Display.no_entry (ord : Ordinary l₀ y) (h : Link f i y z)
    (cy : Cone f l₀ r x z) (pos : Position b homes tickets y i j) (l : Le r' j) :
    Le r i ∧ Cone f l₀ r x y := by
  have hg : Le r i := by
    rcases SetTree.Build.compare _ _ (h.pos dv.raw.words).2 fire.2.2.1.1 with low|u
    · have n := (dv.raw.prior _ _ _ h).1
      have nz := dv.raw.inside _ _ _ n h
      obtain ⟨pl,_⟩ := dv.border_coord s fire pivot bank₀ nz cy
      have t := pl.earlier dv.raw.words (pivot.old.2 _ low) (h.pos dv.raw.words).1
      have p := dv.bill.positions s dv.raw dv.rows n ord (.edge h) bank₀.base
        (h.pos dv.raw.words).2 (.inr rfl) t pos
      have lt := (dv.prefix_row s fire pivot bank₀ next₀ nz cy t p).mpr low
      exact (SetTree.irrefl _ (Le.up l pivot.ord lt)).elim
    exact u.symm.imp id Eq.symm
  exact ⟨hg,fire.2.2.2.2 _ _ _ ord hg h cy⟩

theorem Display.base_endpoint (n : mem y d) (q : Interior f l₀ r x y) :
    Endpoint b homes tickets y r r' := by
  have eq := dv.rows.at_heat s dv.raw n q.1 fire.2.2.1
  by_cases hx : mem x homes
  · have hy := eq.mpr hx
    obtain ⟨_,l,_⟩ := q.at_base s dv.raw n
    have pl := link_place l
    obtain ⟨_,a⟩ := dv.bill.1.coord hy pl bank₀.base fire.2.2.1.1
    have e := dv.bill.blue_base s dv.raw dv.rows bank₀ next₀ ⟨hx,nr⟩ fire.2.2.1 n q
      pivot.size pivot.pos ((Endpoint.local_iff hx).mp pivot.coord) a
    exact .inl ⟨hy,later_same e pivot.step
      (member_ord bank₀.cap (dv.bill.1.boundary bank₀ hy pl a)) pivot.ord ▸ a⟩
  exact .inr ⟨fun h => hx (eq.mp h),pivot.away hx fire.2.2.1.1⟩

#print axioms Display.no_entry
#print axioms Display.base_endpoint

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
