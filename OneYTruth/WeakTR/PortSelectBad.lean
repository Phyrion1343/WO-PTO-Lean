import OneYTruth.WeakTR.PortSelectIssue

/-! The chosen move keeps the actual witness at both kinds of call. -/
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

/-- A bare turn after the minimization at (7). -/
def PaidTurn (J : Class₂ A) (b t good scene d p f l u y : Obj A) :=
  Erase p f l u y ∨
  (∃ x j h n, CanPay f l u j ∧ Link f j u x ∧ x ≠ zero A ∧
    mem (zero A) n ∧ ListAt f u x j n h ∧ Result p f l u x j h y) ∨
  (∃ x c, HeatStep d p f l u x c y) ∨
  (Link f (tag₁ A) u (zero A) ∧ ∃ m, IsOrd m ∧ Delta p f l u m y) ∨
  (∃ w j m v, lookup f u w ∧ Guards w ∧ MayRead f l u j ∧
    Tender J b w j m v ∧ Install p f l u m v y ∧ mem v scene) ∨
  ∃ j, CanPay f l u j ∧ Link f j u (zero A) ∧ mem (tag₁ A) j ∧
    ChosenIssue J b t good p f l u j y

def Selected (J : Class₂ A) (b t good scene d p f l y : Obj A) :=
  SplitMove (tag₁ A) d p f l y ∨
    ∃ u, Bare d p l u ∧ u ≠ zero A ∧ PaidTurn J b t good scene d p f l u y

theorem select_bad (bk : Directory s a J) (ba : mem b a)
    (fr : Frozen (LockedPlay J b) J b scene top good lib) (tab : Archive b good lib t)
    (ch : Choices J b scene) (sv : SimpleRecord b (Diagram d p₀ f l₀))
    (stars : Based (Diagram d p₀ f l₀)) (root : ¬ Kind l₀ (zero A) (normal A))
    (inside : mem (Diagram d p₀ f l₀) scene) (bad : Bad (LockedPlay J b) (Diagram d p₀ f l₀)) :
    ∃ z, LockedPlay J b (Diagram d p₀ f l₀) z ∧ mem z scene ∧ Bad (LockedPlay J b) z ∧
      Selected J b t good scene d p₀ f l₀ z := by
  obtain ⟨y,v,into,atv,k,h⟩ := ch _ inside bad
  have step := k.forget
  obtain ⟨_,frm,mv⟩ := k.unpack
  rcases mv with mv|⟨u,tip,n,mv⟩
  · exact ⟨y,step,into,h,.inl mv⟩
  have done (q : PaidTurn J b t good scene d p₀ f l₀ u y) :
      Selected J b t good scene d p₀ f l₀ y := .inr ⟨u,tip,n,q⟩
  rcases mv with (e|⟨x,j,g,c,pay,l,ne,p,list,res⟩|e|⟨r,i,o,q⟩)|⟨_,w,j,m,k,g,r,a,i⟩
  · exact ⟨y,step,into,h,done (.inl e)⟩
  · by_cases ix : x = zero A
    · subst x
      have nn : j ≠ tag₁ A := fun e => ne ⟨rfl,rfl,e⟩
      obtain ⟨z,zs,zi,zb,k⟩ := choose_issue s bk ba fr tab frm sv stars root inside tip pay l nn res h
      refine ⟨z,zs,zi,zb,.inr ⟨u,tip,n,?_⟩⟩
      have pos := l.pos frm.words
      rcases k with k|k
      · exact .inl k
      exact .inr (.inr (.inr (.inr (.inr
        ⟨j,pay,l,(first_le pos.2 pos.1).resolve_right (Ne.symm nn),k⟩))))
    exact ⟨y,step,into,h,done (.inr (.inl ⟨x,j,g,c,pay,l,ix,p,list,res⟩))⟩
  · exact ⟨y,step,into,h,done (.inr (.inr (.inl e)))⟩
  · have link := (r.resolve_left (fun a => a.1 rfl)).2.2
    exact ⟨y,step,into,h,done (.inr (.inr (.inr (.inl ⟨link,i,o,q⟩))))⟩
  exact ⟨y,step,into,h,done (.inr (.inr (.inr (.inr (.inl ⟨w,j,m,v,k,g,r,a,i,atv⟩)))))⟩

#print axioms select_bad
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
