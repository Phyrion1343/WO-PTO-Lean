import OneYTruth.WeakTR.PortIsolated

/-! §2.3, classification before charging. A direct issue is an actual independent good forest of the same test. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BareMove.unlocked {o o' : Obj A} (l : o ≠ tag₁ A) (r : o' ≠ tag₁ A)
    (p : BareMove o d p₀ f l₀ u z) : BareMove o' d p₀ f l₀ u z := by
  unfold BareMove RealMove ResetAt at *
  simpa only [l,r, false_and, not_false_eq_true, true_and, or_false, ne_eq] using p

def HiddenIssue (K : Class₂ A) (x z : Obj A) :=
  Framed z ∧ ∃ e p f l u y, x = Diagram e p f l ∧ Frame e p f l ∧ Bare e p l u ∧
    (∀ i v, ¬ Link f i u v) ∧ Framed y ∧ ¬Bad K y ∧ Detached p f l u z y

theorem direct_step (bk : Directory s a J) (ba : mem b a) (n : WordAt b d r b)
    (p : Sealed t d r b w) (c : Word (zero A) b w)
    (ih : Accepted (Endorsed J) t d r b)
    (h : Common w x) (step : Test J d x z) :
    SimplePlay (prior J d) d x z ∨ HiddenIssue (Test J d) x z := by
  obtain ⟨_,_,f₁,_,rfl,h⟩ := h
  obtain ⟨target,frm,v⟩ := RunMove.unpack.mp step
  have ne := (tag₁₂ A).symm
  rcases v with ⟨_,_,_,_,v⟩|⟨u,m,_,v|⟨_,f₀,j,k,y,l,g,q,i,u₀⟩⟩
  · exact .inl (RunMove.unpack.mpr ⟨target,frm,.inl ⟨_,_,_,fun t => (ne t.1).elim,v⟩⟩)
  · exact .inl (RunMove.unpack.mpr ⟨target,frm,.inr ⟨_,m,fun t => ne t.1,
      .inl (BareMove.unlocked (tag₀₁ A) ne v)⟩⟩)
  by_cases y₀ : ∃ i x, Link f₁ i u x
  · exact .inl (RunMove.unpack.mpr ⟨target,frm,.inr ⟨_,m,fun t => ne t.1,
      .inr ⟨.inr y₀,_,_,_,_,l,g,q,i,u₀⟩⟩⟩)
  obtain rfl := (h.at_link l).resolve_right (fun ⟨_,r⟩ => y₀ ⟨_,_,r⟩)
  obtain ⟨kd,e⟩ := p.entry n c ih i
  have db := n.2.2.1.chain n.2.2.2.1 n.1
  have kb := kd.chain db n.1
  have ka := kb.up (Rules.Book.dom bk) ba
  obtain ⟨⟨_,_,_,_,rfl,tm⟩,_⟩ := (bk.entry s ka).mp e
  exact .inr ⟨target,_,_,_,_,_,_,rfl,frm,m,fun _ _ l => y₀ ⟨_,_,l⟩,
    ⟨_,_,_,_,rfl,tm.2.2.1⟩,bk.safe s ka e (bk.prior s d) (fun _ _ _ p => p.2) d,
    u₀.detached s frm l (p.initial kd n.left) c kb⟩

#print axioms direct_step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
