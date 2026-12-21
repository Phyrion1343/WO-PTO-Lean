import OneYTruth.WeakTR.PortOtherTails

/-! Extending an actual registered history. Its first coordinate is discarded exactly on complete exit. -/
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


theorem EndsIn.invoice (p : EndsIn u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem (zero A) b)
    (eq : y = Diagram b p₂ W₀ l₂) : Occupies D p₀ i v e p₁ f' l₁ y := by
  obtain ⟨_,_,_,_,E,rfl,f,k,x⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨r,rfl⟩ := code_row s k.low k.single f.size (fun _ _ a => (k.ends a).1)
  refine ⟨_,_,_,_,r,rfl,f,n,k,?_⟩
  intro z
  constructor
  · rintro ⟨j,p⟩
    have h := (k.ends p).2
    exact ⟨h,(q.range z h).mpr (x.lower p)⟩
  rintro ⟨h,t⟩
  exact (x.cover z h).resolve_left ((q.range z h).mp t)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem EndsIn.empty (p : EndsIn u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (eq : y = Diagram (zero A) p₂ W₀ l₂) :
    ∀ w, mem w e → ¬Hidden D p₀ p₁ i w := by
  obtain ⟨_,_,_,_,E,rfl,_,k,x⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  intro w n h
  obtain ⟨_,l⟩ := (x.cover _ n).resolve_left ((q.range _ n).mp h)
  exact SetTree.zero _ _ (k.ends l).1

variable (book : Register.Ledger J K scene b g t a h c)
include book

theorem EndsIn.charge (p : EndsIn u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem k a)
    (r : Bill J scene g h a x m n₀) (j : J x y) (l : mem y scene) :
    ∃ o, Receipt J D scene g h a p₀ i v e p₁ f' l₁ k o ∧ mem o n₀ := by
  obtain ⟨d,p',f'',l',_,eq,frm,_⟩ := id p
  rcases at_zero frm.tree.ord with z|z
  · subst d
    exact ⟨k,.inl ⟨rfl,p.empty q eq⟩,r.exit book n⟩
  obtain ⟨o,r',k'⟩ := r.step book j l n
  exact ⟨o,.inr ⟨y,p.invoice s q z eq,r'⟩,k'⟩

theorem EndsIn.start (p : EndsIn u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem k a)
    (j : ¬ Bad J y) (l : mem y scene) :
    ∃ o, Receipt J D scene g h a p₀ i v e p₁ f' l₁ k o ∧ mem o c := by
  obtain ⟨d,p',f'',l',_,eq,frm,_⟩ := id p
  rcases at_zero frm.tree.ord with z|z
  · subst d
    exact ⟨k,.inl ⟨rfl,p.empty q eq⟩,book.scale.extends n⟩
  obtain ⟨o,r',k'⟩ := Bill.issue book l j n
  exact ⟨o,.inr ⟨y,p.invoice s q z eq,r'⟩,k'⟩

#print axioms EndsIn.charge
#print axioms EndsIn.start

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
