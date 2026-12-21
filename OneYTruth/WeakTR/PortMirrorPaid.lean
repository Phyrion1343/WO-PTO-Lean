import OneYTruth.WeakTR.PortSelectBad

/-! Each selected turn inside an issued body is a genuine move of its one-port test. -/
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

variable {host l₄ : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
    (sf : Suffix D b d d') (end₀ : D u u') (lim : Le b d') (before : mem host b)
    (tip : Bare d' p₁ l₁ u') (root₀ : ¬ Kind l₁ (zero A) (normal A))
include src raw col sf end₀ lim before tip root₀

theorem Mirrored.paid (fr : Frozen (LockedPlay J base) J base scene top good key)
    (tab : Archive base good key lib) (o : IsOrd base) (view : Framed y)
    (act : PaidTurn J base lib good scene d' p₁ f' l₁ u' y) :
    MirrorStep lib base (Test J (tag₁ A)) b host p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  rcases act with erase|⟨x,j,g,n,pay,target,ne,p,lst,res⟩|⟨x,c,q⟩|⟨p,m,ord,d₁⟩|
    ⟨w,j,m,v,k,g,r,t,i,inside⟩|⟨j,pay,p,lt,h,a,h',z,is,saved,new,sv,stars,cert,_⟩
  · exact col.delete s sf end₀ src raw lim before tip (tag₀₁ A) erase (prior J (tag₁ A)) (tag₁ A)
  · exact col.real s sf end₀ src raw lim before tip (tag₀₁ A) fr.closed fr.numbers o pay
      target ne p lst res (prior J (tag₁ A)) (tag₁ A)
  · exact col.heat s sf end₀ src raw lim before tip (tag₀₁ A) fr.closed fr.numbers root₀
      q view (prior J (tag₁ A)) (tag₁ A)
  · exact col.reset s sf end₀ src raw lim before tip (tag₀₁ A) d₁ ord p (prior J (tag₁ A)) (tag₁ A)
  · rcases t with t|⟨_,t⟩
    · exact col.shared s src raw sf end₀ lim before tip root₀ fr.closed fr.numbers o view k g r t i J
    exact col.star_call s src raw sf end₀ lim before tip root₀ fr.closed fr.numbers o view k g r t i
      fr tab inside
  obtain ⟨_,issuer⟩ := raw.word tip.1.1
  exact col.issue s src raw sf end₀ lim before tip root₀ fr.closed fr.numbers view tab issuer pay p
    lt is cert saved sv stars new

#print axioms Mirrored.paid
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
