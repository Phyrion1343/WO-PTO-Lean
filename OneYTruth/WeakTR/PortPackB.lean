import OneYTruth.WeakTR.PortReplug

/-! Type B answers for any qualified arity, with their actual substituted words. -/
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


def WrapB (e h f i z : Obj A) := ∃ w, lookup f i w ∧ Substitute e w h z

theorem wrapB_low (e₀ : Shown B Γ p) (h₀ : Shown B Γ q) (f₀ : Shown B Γ l) (i₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => WrapB (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
      (substitute_def s (e₀.comp (m1.ground B)) h1 (h₀.comp (m1.ground B)) (z₀.comp (m1.ground B)))))


theorem Substitute.unique (m : Word (zero A) d w) (p : Substitute e w h y)
    (q : Substitute e w h z) : y = z := by
  rcases p with ⟨p,rfl⟩|⟨_,_,_,p,k⟩ <;>
    rcases q with ⟨q,rfl⟩|⟨_,_,_,q,k'⟩
  · rfl
  · exact (p.no_formal q.arity).elim
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q m
  exact k.unique k'

theorem wrapB_map (tm : Template e d p₀ f l₀) (hw : Word (zero A) e h) :
    MapOn (WrapB e h f) d := by
  have frm := tm.2.2.1
  intro i m
  obtain ⟨w,u⟩ := frm.word m
  obtain ⟨_,_,v⟩ := frm.words.2 _ _ u
  obtain ⟨z,q⟩ : ∃ z, Substitute e w h z := by
    rcases (tm.2.2.2 _ _ u).1 with a|⟨_,_,_,a⟩
    · exact ⟨_,.inl ⟨a,rfl⟩⟩
    obtain ⟨_,_,b⟩ := plug s a.2.1.1 (a.end_at s v).1 hw a.le (.inr rfl)
    exact ⟨_,.inr ⟨_,_,_,a,b⟩⟩
  refine ⟨_,⟨_,u,q⟩,?_⟩
  rintro _ ⟨_,l,t⟩
  obtain rfl := frm.full.single l u
  exact Substitute.unique s v t q

theorem wrapB (tm : Template e d p₀ f l₀) (wa : WordAt b a r e) (t : Obj A) :
    ∃ h g, Word (zero A) e h ∧ Sealed t a r e h ∧ Template a d p₀ g l₀ ∧
    ∀ i w z, lookup f i w → lookup g i z → Substitute e w h z := by
  have frm := tm.2.2.1
  obtain ⟨h,v,k⟩ := sealed_word s wa t
  have map := wrapB_map s tm v
  obtain ⟨g,_,ex⟩ := graph s (D:=WrapB e h f)
    (fun i z => wrapB_low s (.const _ _) (.const _ _) (.const _ _) i z)
    (finite_num s frm.size) map
  have total := Exact.total ex map
  have mat (i w z) (u : lookup f i w) (p : lookup g i z) : Substitute e w h z := by
    obtain ⟨_,_,q,l⟩ := (Exact.get ex).mp p
    obtain rfl := frm.full.single q u
    exact l
  have al : Aligned (Primary t a r e) d f g := by
    refine ⟨primary_off _ _ _ _,frm.full,total,?_⟩
    intro i w z u p
    obtain ⟨_,_,q⟩ := frm.words.2 _ _ u
    exact ⟨_,q,Substitute.compare s k v.finite q (mat _ _ _ u p)⟩
  refine ⟨_,_,v,k,⟨wa.left,wa.2.1,al.right_frame frm,?_⟩,mat⟩
  intro i z p
  obtain ⟨_,u⟩ := frm.word (total.domain p)
  obtain ⟨l,w⟩ := Substitute.template s k v wa.2.1 (mat _ _ _ u p)
  exact ⟨l,fun m => w ((tm.2.2.2 _ _ u).2.1 m),tm.ordMarks⟩

theorem packetB (tm : IsTemplate e x) (wa : WordAt b a r e) (t : Obj A) :
    ∃ y, MakeB t a r e x y := by
  obtain ⟨_,_,_,_,rfl,p⟩ := tm
  obtain ⟨_,_,h,k,q,v⟩ := wrapB s p wa t
  exact ⟨_,_,_,_,_,_,_,rfl,rfl,p,q,k,h.finite,v⟩

#print axioms packetB

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
