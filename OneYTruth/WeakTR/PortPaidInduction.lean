import OneYTruth.WeakTR.PortPayments

/-! §4 and §6.3. Reduce the induction to individual visible payments inside a fixed reserve. -/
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


def Pays (s : Source.Model true B) (A : Numbers B) (n : ℕ) :=
  ∀ ⦃J K op cost : Class₂ A⦄ ⦃a b scene top good lib T Θ₀ Θ₁ cap bound high⦄,
    Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high →
    mem (zero A) b → Payments J K op cost n b scene bound Θ₀ cap

theorem locked_succ (locked : LockedAssertion s A k₀) (pay : Pays s A k₀) :
    LockedAssertion s A (k₀+1) := by
  apply locked_step s
  rintro a J bk b _ ba ⟨_,w,_,_,_,p,f,l,rfl,cfg⟩ bad
  obtain ⟨_,step,_⟩ := bad.move s
  have src := (RunMove.unpack.mp step).2.1
  obtain ⟨K,op,cost,scene,_,_,_,_,Θ₀,_,cap,bound,_,i,rs⟩ :=
    reserve s bk ba (Diagram (slot A (tailSize k₀)) p f l)
  obtain ⟨_,_,_,_,dv,no⟩ := cfg.initial s rs src
  have start := dv.current s rs cfg.pos (cfg.record src) cfg.root i (z_one A)
  have low : WRel (Current op cost k₀ b bound Θ₀ cap scene w) :=
    fun u v => current_def s rs.coords.wide rs.weights.wide _ _ _ _ _ _ _ u v
  have q : WRel (LockedPlay K bound) := RunMove.low s (rs.book.wide s) _ _
  refine no (simulate s (J:=LockedPlay J b) (K:=LockedPlay K bound)
    (L:=Current op cost k₀ b bound Θ₀ cap scene w)
    (RunMove.low s (bk.wide s) _ _) q low ?_ start bad)
  rintro _ _ ⟨m,sv,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,t,r,disp⟩ h
  exact disp.read.advance s rs cfg.pos cfg.base sv r t m locked (pay rs cfg.pos) h

theorem packet_induction (all : ∀ k, Pays s A k) (n : ℕ) :
    LockedAssertion s A n ∧ OpenAssertion s A n := by
  have p : LockedAssertion s A n := by
    induction n with
    | zero => exact locked_zero s A
    | succ k ih => exact locked_succ s ih (all k)
  exact ⟨p,open_of_locked s n p⟩

#print axioms packet_induction

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
