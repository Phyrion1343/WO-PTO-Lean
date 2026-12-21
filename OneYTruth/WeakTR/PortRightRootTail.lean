import OneYTruth.WeakTR.PortRightResetTurn

/-! When the deleted high column is a root, store its suffix on b itself, beyond the displayed forest. -/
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

def Topped (M : ℕ) (ι : N) (K D J : Class₂ A) (d p f l a : Obj A) :=
  Matches ht₀ M ι D d p f l ∧ Stock ht₀ M ι K D J l a ∧
    ∀ i y, D i y → mem y a

def WithBase (M : ℕ) (ι : N) (K : Class₂ A) (z a m : Obj A) :=
  ∃ D J d p f l, WRel D ∧ WRel J ∧ z = Diagram d p f l ∧ Topped ht₀ M ι K D J d p f l a ∧
    Receipt ht₀ M ι K (slot A 3) a (width ht₀ A M ι) m

def Outcome (M : ℕ) (ι : N) (K : Class₂ A) (z : Obj A) :=
  Follows ht₀ M ι K z ∨ ∃ w a m, RightMove z w ∧ Le (slot A 7) a ∧ WithBase ht₀ M ι K w a m

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.root_turn (low : WRel D) (tab : WRel J)
    (last : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u')
    (p : Receipt ht₀ M ι₁ K (slot A 3) u' (width ht₀ A M ι₁) m) :
    Outcome ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have br := bd.clean s low last fr.fin
  obtain ⟨_,step,⟨_,_,_,rfl,_,_,lab⟩,_,_,_,_,eq,tgt⟩ := bd.mt.erase s last fr br
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  refine .inr ⟨_,_,_,step,(bd.mt.ends last).2.1,_,_,_,_,_,_,trim_low s low _,tab,rfl,
    ⟨tgt,?_,fun _ _ v => (bd.mt.order v.2 last).mp v.1⟩,p⟩
  apply (bd.prune s low last fr.fin).kept fr
  intro i x m p
  exact ⟨fun ⟨_,h⟩ => ⟨_,lab.get.mpr ⟨p.1,h⟩⟩,
    fun ⟨_,h⟩ => ⟨_,(lab.get.mp h).2⟩⟩

theorem Board.turn (low : WRel D) (tab : WRel J)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (book : Ledger ht₀ M t K) (step : Cheapest ht₀ A M ι₀ ι₁)
    (base : Stats ht₀ A M ι₀ (slot A 3) (tag₁ A) (tag₁ A))
    (len : mem (slot A 7) (width ht₀ A M ι₀)) :
    Outcome ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have z := (numeral_ord _ _).1 _ len _ ((slot_lt A 0 7).mpr (by decide))
  obtain ⟨u,tip⟩ := precedes (full _ _) z
  rcases bd.stock.cover (tip.2 _ len) tip.1 with ⟨i,v⟩|h
  · rcases at_zero (numeral_ord A ((countNo ht₀ M).app ι₁)) with n|n
    · exact .inl (bd.zero_turn s low tab v tip step.1.1 n.symm)
    rcases bd.regular_turn s low tab cl nums v tip step.1.1 n with h|⟨r,g⟩
    · exact .inl h
    rcases bd.reset_turn s low tab book v tip step n base r g with h|⟨_,p⟩
    · exact .inl h
    exact bd.root_turn s low tab v (frozen_size ht₀ step.1.1 tip) p
  exact .inl (bd.hidden_turn s low tab cl nums book step.1.1 tip h)
#print axioms Board.turn

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
