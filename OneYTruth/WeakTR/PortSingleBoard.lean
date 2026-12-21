import OneYTruth.WeakTR.PortSingleInitial

/-! The initial receipt, when present, belongs to the second chip. Every column past that chip is in the receipt. -/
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


omit [Nonempty R] in
theorem initial_board (frm : Frame (slot A 3) p₀ f l₀) :
    ResultBoard ht₀ M ι₀ K (Diagram (slot A 3) p₀ f l₀) := by
  let sz := width ht₀ A M ι₀
  let J := Refile (fun _ _ => False) (slot A 5) (slot A 6) sz
  have key (l : mem (slot A 6) sz) : Filed J (slot A 5) (slot A 6) sz := .inl ⟨rfl,l,rfl⟩
  have data (l : mem (slot A 6) sz) : Receipt ht₀ M ι₀ K (slot A 5) (slot A 6) sz m := by
    rcases pₛ.2.2 with ⟨_,e⟩|q
    · exact (SetTree.irrefl _ (e ▸ l)).elim
    exact q
  have marked₂ : MarkAt l₀ (slot A 2) m :=
    ⟨_,cfg.marks.get (j:=2) (by decide) (by decide)⟩
  refine ⟨Initial A,J,_,_,_,_,firstRange_low s A _,refile_low s (empty_rel s A) _ _ _,rfl,
    initial_matches pₛ cfg frm,refile_single (by intro _ _ _ h;exact h.elim),?_,?_,?_⟩
  · rintro _ _ (⟨rfl,h,rfl⟩|⟨_,h⟩)
    · exact ⟨_,_,_,_,rfl,⟨2,by decide,rfl,rfl⟩,marked₂,data h,.inr rfl⟩
    exact h.elim
  · rintro _ _ z ⟨j,n,rfl,rfl⟩ a ne
    have h : MarkAt l₀ (slot A j) (if j = lastG 0 then m else zero A) :=
      ⟨_,cfg.marks.get (Nat.zero_le j) n⟩
    by_cases eq : j = lastG 0
    · rw [if_pos eq] at h
      obtain rfl := a.unique frm.data.single h
      have l := (six pₛ).resolve_right (fun e => ne
        ((pₛ.2.2.resolve_right (fun v => SetTree.irrefl _ (e ▸ v.within))).1))
      subst j
      exact ⟨_,key l⟩
    rw [if_neg eq] at h
    exact (ne (a.unique frm.data.single h)).elim
  intro y h l
  have o := numeral_ord A ((widthNo ht₀ M).app ι₀)
  rcases SetTree.Build.compare _ _ (member_ord o l) (numeral_ord A (digit A 6)) with t|t
  · obtain ⟨j,n,rfl⟩ := (below_slot A 6 _).mp t
    have le := (Local.Diagram.slot_le A 3 j).mp h
    exact .inl ⟨_,j-3,by omega,rfl,congrArg (slot A) (by omega)⟩
  have p : Le (slot A 6) y := t.symm.imp_right Eq.symm
  exact .inr ⟨_,_,_,key (p.up o l),p,l⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
