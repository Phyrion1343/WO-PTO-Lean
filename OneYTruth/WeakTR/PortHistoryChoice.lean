import OneYTruth.WeakTR.PortHistoryOrder

/-! Least available child of a prefix. The prefix may have any internally finite length and the subset of histories is an arbitrary real parameter. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

def Beats (K : Class₂ A) (f g i : Obj A) :=
  EqualBelow f g i ∧ ∃ x, lookup f i x ∧ ∀ y, lookup g i y → K x y

def Best (K : Class₂ A) (a f i : Obj A) :=
  mem f a ∧ ∀ g, mem g a → ∀ j, (mem j i ∨ j = i) → ¬Beats K g f j

def Choices (a f i x : Obj A) := ∃ g, mem g a ∧ EqualBelow g f i ∧ lookup g i x

theorem best_def (k : WRel K) (a : Obj A) : WRel (Best K a) := by
  intro X Γ f i h v
  refine (Defined.arithmetic s (h.mem (.const _ a))).and (allObj s ?_)
  intro Y Δ π m g l
  refine (Defined.arithmetic s (l.mem (.const _ a))).imp (allObj s ?_)
  intro Z Θ ρ n j u
  let p := (m.trans n).ground B
  let q := l.comp (n.ground B)
  refine (Defined.arithmetic s ((u.mem (v.comp p)).or (u.eq (v.comp p)))).imp
    (((equal_def s q (h.comp p) u).and (exObj s ?_)).neg)
  intro W Λ σ r x e
  let w := r.ground B
  refine (Defined.arithmetic s ((q.comp w).entry (u.comp w) e)).and (allObj s ?_)
  intro T Ξ τ t y b
  let z := (r.trans t).ground B
  exact (Defined.arithmetic s (((h.comp p).comp z).entry (u.comp z) b)).imp
    (k (e.comp (t.ground B)) b)

theorem choices_def (a f i : Obj A) : Wide (Choices a f i) := by
  intro X Γ x u
  refine exObj s ?_
  intro Y Δ π m g b
  exact (Defined.arithmetic s (b.mem (.const _ a))).and
    ((equal_def s b (.const _ f) (.const _ i)).and
      (Defined.arithmetic s (b.entry (.const _ i) (u.comp (m.ground B)))))

variable (o : Ordered d K) (laws : ∀ f, mem f a → Legal J d f)
include o laws

theorem least_child (hf : mem f a) (w : ∃ x, Choices a f i x)
    (prev : ∀ h, mem h a → ∀ j, mem j i → ¬Beats K h f j) :
    ∃ g x, Best K a g i ∧ EqualBelow g f i ∧ lookup g i x := by
  obtain ⟨z,k⟩ := Wide.separate s (P:=Choices a f i) (choices_def s a f i) d
  have b (x) (p : Choices a f i x) : mem x z := by
    obtain ⟨g,v,h,t⟩ := p
    exact (k _).mpr ⟨(laws _ v).1.in_set t,g,v,h,t⟩
  obtain ⟨x,r⟩ := w
  obtain ⟨x,p,t⟩ := o.least z (fun _ j => ((k _).mp j).1) ⟨x,b _ r⟩
  obtain ⟨_,g,v,h,y⟩ := (k _).mp p
  refine ⟨g,x,⟨v,?_⟩,h,y⟩
  rintro u m j (q|rfl) ⟨e,w,c,n⟩
  · refine prev u m j q ⟨fun r a z t => h r (((laws _ v).1.ord y).1 _ q _ a) z
      (e r a z t),w,c,?_⟩
    intro z u
    obtain ⟨x',p⟩ := (laws g v).1.get y q
    exact (laws _ hf).1.unique (h j q x' p) u ▸ n x' p
  exact t w (b _ ⟨u,m,fun r a z t => h r a z (e r a z t),c⟩) (n x y)
#print axioms least_child
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
