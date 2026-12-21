import OneYTruth.WeakTR.PortPacketRestLow

/-! §5.1. Freeze the original answers and marks before constructing the two scales and the larger directory. -/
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

open Spacing
variable {op cost : Class₂ A} {T cap Θ₀ Θ₁ bound high : Obj A}

/-- Here `top` bounds every old coordinate and every old label. The two
banks code Θ = ω^(top+1) and A + ω^(Θ+1), respectively. -/
structure Reserve (s : Source.Model true B) (J K op cost : Class₂ A)
    (a b scene top good lib T Θ₀ Θ₁ cap bound high : Obj A) : Prop where
  old : Directory s a J
  index : mem b a
  choices : Choices J b scene
  frozen : Frozen (LockedPlay J b) J b scene top good lib
  marks : Register.Later top T
  weights : Bank cost T (zero A) Θ₀
  tickets : Register.Later Θ₀ Θ₁
  coords : Bank op Θ₁ b cap
  above : mem cap bound
  later : mem top bound
  larger : mem a bound
  finish : Register.Later bound high
  book : Directory s high K
  agree : ∀ i, mem i a → ∀ x, J i x ↔ K i x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem joint_bound (h : IsOrd a) (k : IsOrd b) :
    ∃ c, IsOrd c ∧ mem a c ∧ mem b c := by
  rcases SetTree.Build.compare _ _ h k with e|rfl|e
  · obtain ⟨c,o,u⟩ := ordinal_next k
    exact ⟨_,o,o.1 _ u.1 _ e,u.1⟩
  · obtain ⟨c,o,u⟩ := ordinal_next h
    exact ⟨_,o,u.1,u.1⟩
  obtain ⟨c,o,u⟩ := ordinal_next h
  exact ⟨_,o,u.1,o.1 _ u.1 _ e⟩

theorem reserve (bk : Directory s a J) (ba : mem b a) (x : Obj A) :
    ∃ K op cost scene top good lib T Θ₀ Θ₁ cap bound high, mem x scene ∧
      Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high := by
  obtain ⟨scene,top,good,lib,m,ch,fr⟩ := close_answers s (J:=J) b x (bk.wide s)
  obtain ⟨T,ot,st⟩ := ordinal_next fr.ord
  obtain ⟨cost,Θ₀,u⟩ := Spacing.bank s ot (zero_ord A)
  obtain ⟨Θ₁,o,v⟩ := ordinal_next u.cap
  have oa : IsOrd a := Rules.Book.dom bk
  obtain ⟨op,cap,r⟩ := Spacing.bank s o (member_ord oa ba)
  obtain ⟨c,h,p,q⟩ := joint_bound r.cap fr.ord
  obtain ⟨bound,t,w,i⟩ := joint_bound h oa
  obtain ⟨high,j,l⟩ := ordinal_next t
  obtain ⟨K,k,e⟩ := bk.grow s j (fun _ n => j.1 _ l.1 _ (t.1 _ i _ n))
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m,bk,ba,ch,fr,st,u,v,r,t.1 _ w _ p,t.1 _ w _ q,i,l,k,e⟩

#print axioms reserve

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
