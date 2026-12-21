import OneYTruth.WeakTR.PortNarrowSteps

/-! Every isolated test uses only its own lower ports even in an extension with a larger catalogue. -/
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


variable {o : Obj A}

theorem Scope.step (p : Scope a' y) (t : RunMove J o a y z) : Scope a' z := by
  obtain ⟨_,_,_,_,rfl,h⟩ := p
  obtain ⟨_,frm,v⟩ := RunMove.unpack.mp t
  rcases v with ⟨_,_,_,_,k⟩|⟨_,_,_,k|k⟩
  · exact k.narrow h
  · exact k.narrow s h frm
  exact k.narrow h frm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem IsTemplate.scope (p : IsTemplate d y) : Scope d y := by
  obtain ⟨_,_,_,_,rfl,h⟩ := p
  exact Scope.at_diagram.mpr fun i w v => (h.2.2.2 i w v).1.narrow

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RunMove.restrict (h : Scope d y) (r : RunMove J o a y z)
    (u : ∀ m v, mem m d → J m v → K m v) (k : IsOrd d) : RunMove K o d y z := by
  obtain ⟨_,_,_,_,rfl,l⟩ := h
  obtain ⟨t,frm,v⟩ := RunMove.unpack.mp r
  apply RunMove.unpack.mpr
  refine ⟨t,frm,?_⟩
  rcases v with p|⟨_,g,n,v|⟨awake,_,_,_,_,w,i,e,q,k'⟩⟩
  · exact .inl p
  · exact .inr ⟨_,g,n,.inl v⟩
  refine .inr ⟨_,g,n,.inr ⟨awake,_,_,_,_,w,i,e,?_,k'⟩⟩
  rcases q with p|⟨_,m⟩
  · exact .inl p
  have le := l _ _ w _ m.1
  exact .inr ⟨le,(External.offers m).external (u _ _ (le.down k m.2.2.1) m.2.2.2.2)⟩

theorem restrict_bad (h : Scope d y) (r : Bad (RunMove J o a) y)
    (u : ∀ m v, mem m d → J m v → K m v) (k : IsOrd d) (j : WRel J) (l : WRel K) :
    Bad (RunMove K o d) y := by
  let P x := Scope d x ∧ Bad (RunMove J o a) x
  have p : Wide P := fun x => (scope_def s (.const _ d) x).and
    (Bad.wide s (J:=RunMove J o a) (RunMove.low s j _ _) x)
  refine bad_of_persists s (S:=P) (J:=RunMove K o d) (RunMove.low s l _ _) p ?_ ⟨h,r⟩
  rintro x ⟨n,b⟩
  obtain ⟨_,q,m⟩ := Bad.move s b
  exact ⟨_,RunMove.restrict n q u k,n.step s q,m⟩

theorem Directory.safe (bk : Directory s b J) (i : mem d b) (p : J d y) (l : WRel K)
    (u : ∀ m v, mem m d → K m v → J m v) (a : Obj A) :
    ¬Bad (RunMove K (tag₀ A) a) y := by
  obtain ⟨t,k⟩ := (bk.entry s i).mp p
  exact fun h => k (restrict_bad s t.scope h (fun m z n o => ⟨n,u m z n o⟩)
    (member_ord (Rules.Book.dom bk) i) l (bk.prior s d))

#print axioms Directory.safe

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
