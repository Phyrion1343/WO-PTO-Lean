import OneYTruth.WeakTR.PortPacketRootChange

/-! §4.1. If only the original sleeping groups remain, clear the singleton root mark. -/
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

def SleepingBad (J : Class₂ A) (b d p f l m : Obj A) :=
  ∃ t, RootChange l t d m ∧ Bad (LockedPlay J b) (Diagram d p f t)

theorem sleeping_low (tst : WRel (LockedPlay J b)) (d p₀ f l₀ : Obj A) :
    Wide (SleepingBad J b d p₀ f l₀) := by
  intro X Γ m u
  refine exObj s ?_
  intro Y Δ π k t v
  exact (rootChange_low s (.const _ _) v (.const _ _) (u.comp (k.ground B))).and
    (Bad.wide s (J:=LockedPlay J b) tst
      ((Expr.const _ d).pair ((Expr.const _ p₀).pair ((Expr.const _ f).pair v))))

theorem sleeping_good (bk : Directory s a J) (ba : mem b a)
    (locked : LockedAssertion s A k₀) (head₀ : StandardHead b w)
    (cfg : Formed k₀ b c w g t p₀ f l₀)
    (r : RootChange l₀ l₁ (slot A (length k₀)) m) (o : IsOrd m) :
    ¬Bad (LockedPlay J b) (Diagram (slot A (length k₀)) p₀ f l₁) := by
  intro bad
  have test : WRel (LockedPlay J b) := RunMove.low s (bk.wide s) _ _
  obtain ⟨i,oi,⟨l,h,u⟩,min⟩ := Wide.minimal s
    (P:=SleepingBad J b (slot A (length k₀)) p₀ f l₀) (sleeping_low s test _ _ _ _)
    ⟨m,o,l₁,r,bad⟩
  obtain ⟨y,step,v⟩ := u.move s
  obtain ⟨tgt,src,mv⟩ := RunMove.unpack.mp step
  by_cases e : i = zero A
  · subst i
    have z := cfg.words.total.domain cfg.root
    obtain rfl := h.same z cfg.marks.total src.data (cfg.empty z)
    exact locked bk b w _ ba head₀ ⟨_,_,_,_,_,_,rfl,cfg⟩ u
  obtain ⟨_,_,rfl,k,lab⟩ := root_only s src tgt (cfg.only_root h oi e src mv)
  exact min _ k ⟨_,h.merge lab,v⟩

#print axioms sleeping_good

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
