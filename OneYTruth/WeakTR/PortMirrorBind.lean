import OneYTruth.WeakTR.PortMirrorLetters

/-! The substitution on a common private answer respects its absolute window. -/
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


variable (left : Suffix K u r e) (right : Suffix L u' r e')
    (off : OffRoot L) (pair₀ : ∀ i j k, K i j → L i k → D j k)
    (len : Word (zero A) c w) (on₀ : OnLetters K w) (on₁ : OnLetters L w)
include left right off pair₀ len on₀ on₁

omit off in
theorem Plain.mirror (p : Plain w) (l : Bind K a w h y) (q : Bind L b w h' z) :
    Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects D lib base y z := by
  have m := p.alphabet.plain l
  have n := p.alphabet.plain q
  exact ⟨Transport.retains s m len left.low left.single on₀,Transport.retains s n len right.low right.single on₁,
    Transport.paired p.alphabet len m n on₁ pair₀ (fun _ h => h)⟩

theorem Bind.mirror (rel : Reflects D lib base h h')
    (o : IsOrd base) (len₀ : Word (zero A) d h) (len₁ : Word (zero A) d h')
    (lim : Le a d) (p : Bind K a w h y) (q : Bind L a w h' z) :
    Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects D lib base y z := by
  rcases p with ⟨p,t⟩|⟨_,_,_,_,p,v,b₀⟩
  · exact p.mirror s (a:=a) (h:=h) left right pair₀ len on₀ on₁ (.inl ⟨p,t⟩) q
  rcases q with ⟨q,_⟩|⟨_,_,_,_,q,v',b₁⟩
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q len
  have f := p.2.1
  have k := p.internal on₁
  have u := Transport.retains s v f.1 left.low left.single (p.internal on₀)
  have w' := Transport.retains s v' f.1 right.low right.single k
  have tail := (p.end_at s len).1
  obtain ⟨_,a₀,r₀⟩ := plug s u tail len₀ p.le lim
  obtain ⟨_,a₁,r₁⟩ := plug s w' tail len₁ p.le lim
  obtain rfl := r₀.unique b₀
  obtain rfl := r₁.unique b₁
  refine ⟨a₀,a₁,Reflects.plug rel len₀ len₁ o lim w' tail a₁ b₀ b₁
    (f.mapped v' k off) ?_ ?_⟩
  · obtain ⟨_,_,_,i,j⟩ := b₁
    exact Transport.paired (fun i z m => .inl (f.2 i z m)) f.1 v v' k pair₀
      (fun _ h => (j _).mpr (.inl ((i _).mpr (.inl h))))
  obtain ⟨_,_,_,_,j⟩ := b₁
  obtain ⟨_,_,k⟩ := p.2.2.1
  exact AllPrivate.reflects k tail (fun _ h => (j _).mpr (.inr h))

#print axioms Bind.mirror

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
