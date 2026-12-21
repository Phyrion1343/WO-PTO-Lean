import OneYTruth.WeakTR.PortSingleStart

/-! Check the three actual heights, both inherited chip edges and the external bottom edge. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (pₛ : PairState ht₀ M ι₀ K m)
    (cfg : Remainder 0 (tag₁ A) (slot A 2) w g t m p₀ f l₀)
include pₛ cfg

section
omit s [Nonempty R] [Nonempty O]
theorem initial_rows (v : Initial A i x) :
    ReadColumn ht₀ M ι₀ (Initial A) f l₀ i x := by
  have chip {i x y} (u : SideCell ht₀ A M ι₀ x y (slot A 2)) (a : lookup f i g)
      (c : Chip l₀ i) : ReadColumn ht₀ M ι₀ (Initial A) f l₀ i x := by
    refine ⟨_,_,_,a,cfg.chips.1,u.1,.inr ⟨c,rfl⟩,?_⟩
    intro r z h
    refine .inr ⟨_,_,_,uniform_letter cfg.chips h,⟨0,by decide,rfl,rfl⟩,?_,u.2.2⟩
    obtain ⟨_,_,q⟩ := h
    obtain ⟨pos,le⟩ := cfg.chips.1.span q
    rcases le with n|rfl
    · have e : r = tag₁ A := Le.same ((slot_next A 1).2 _ n)
        (first_le (member_ord cfg.high n) pos) (numeral_ord _ _)
      subst r
      exact .one
    exact .lift (z_one _) (slot_next _ _)
  obtain ⟨j,t,rfl,rfl⟩ := v
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · refine ⟨_,_,_,cfg.root,cfg.base.locked.1,pₛ.1.1,.inl ⟨.inl cfg.normal,rfl⟩,?_⟩
    intro i z l
    have u : Span (zero A) (tag₁ A) i := by
      obtain ⟨_,_,q⟩ := l
      exact cfg.base.locked.1.span q
    have e := Le.same u.2 (first_le (Le.ord u.2 cfg.base.locked.1.finish) u.1)
      cfg.base.locked.1.finish
    subst i
    exact .inl ⟨cfg.base.locked.1.unique l cfg.base.locked.2.1,rfl,rfl,rfl⟩
  · exact chip pₛ.2.1.1 (cfg.words.get (j:=1) (by decide) (by decide))
      (.inl ⟨_,cfg.marks.get (j:=1) (by decide) (by decide)⟩)
  exact chip pₛ.2.1.2 (cfg.words.get (j:=2) (by decide) (by decide))
    (.inr ⟨_,cfg.marks.get (j:=2) (by decide) (by decide)⟩)

omit cfg in
theorem six : Le (slot A 6) (width ht₀ A M ι₀) :=
  pₛ.2.2.elim (fun h => .inr h.2) (fun h => .inl h.within)

theorem initial_matches (frm : Frame (slot A 3) p₀ f l₀) :
    Matches ht₀ M ι₀ (Initial A) (slot A 3) p₀ f l₀ := by
  refine ⟨frm,?_,?_,?_,?_,fun p => initial_bottom pₛ cfg.parent p,
    fun p => initial_rows pₛ cfg p⟩
  · rintro i x y ⟨_,_,rfl,rfl⟩ ⟨_,_,e,rfl⟩
    obtain rfl := slot_inj e
    rfl
  · rintro _ _ ⟨j,n,rfl,rfl⟩
    exact ⟨(slot_lt _ _ _).mpr n,(Local.Diagram.slot_le _ _ _).mpr (by omega),
      (six pₛ).down (numeral_ord _ _) ((slot_lt _ _ _).mpr (by omega))⟩
  · intro i h
    obtain ⟨j,n,rfl⟩ := (below_slot _ _ _).mp h
    exact ⟨_,j,n,rfl,rfl⟩
  rintro _ _ _ _ ⟨_,_,rfl,rfl⟩ ⟨_,_,rfl,rfl⟩
  rw [slot_lt,slot_lt]
  omega
end

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
