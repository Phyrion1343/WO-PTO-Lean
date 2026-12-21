import OneYTruth.WeakTR.PortRightBottomBatch

/-! Every hidden terminal, gate or strict descendant, realizes a strict move of the displayed game. -/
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

def ResultBoard (M : ℕ) (ι : N) (K : Class₂ A) (z : Obj A) :=
  ∃ D J d p f l, WRel D ∧ WRel J ∧ z = Diagram d p f l ∧ Board (ht₀:=ht₀) M ι K D J d p f l

def Follows (M : ℕ) (ι : N) (K : Class₂ A) (z : Obj A) :=
  ∃ w, RightMove z w ∧ ResultBoard ht₀ M ι K w

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.hidden_turn (low : WRel D) (tab : WRel J)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (book : Ledger ht₀ M t K) (st : B.test (stepIndex M) ι₀ ι₁)
    (tip : Register.Later u (width ht₀ A M ι₀)) (p : HiddenAt J u) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  obtain ⟨x,a,e,k,_,n⟩ := p
  obtain ⟨_,_,_,_,r,h⟩ := bd.stock.ticket k
  have ee : e = width ht₀ A M ι₀ := by
    rcases h with l|l
    · exact (opposite (member_ord (numeral_ord _ _) tip.1) (tip.2 _ l) n).elim
    exact l
  subst e
  obtain ⟨i,m,q,ex,v,bound⟩ := bd.expose s low k
  rcases v.active s book st tip with ⟨_,l,w⟩|⟨mv,_,l,w⟩
  · obtain ⟨_,t',b⟩ := bd.inner s low k q ex (frozen_size ht₀ st tip) l w
    exact ⟨_,t',_,_,_,_,_,_,low,refile_low s tab _ _ _,rfl,b⟩
  have g := member_ord (numeral_ord _ _) tip.1
  have old : ∀ i y, D i y → mem y u :=
    fun _ _ b => Le.down (tip.2 _ v.within) g (bound _ _ b)
  obtain ⟨_,_,_,_,_,_,step,mt,_,_,_,_,_,sm,lg,lab,rep⟩ :=
    bd.mt.gate s low cl nums q ex l old mv
  have z := bd.bottom_batch s low k q ex mv l w sm lg mt lab rep
  exact ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,
    sent_low s ht₀ _ _ (refile_low s tab _ _ _) _,rfl,z⟩

#print axioms Board.hidden_turn

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
