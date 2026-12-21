import OneYTruth.WeakTR.PortPortion

/-! The visible and raw installations use the same formal interval and the same private suffix. -/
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

variable (left : Suffix K u r e) (right : Suffix L u' r e')
    (pair₀ : ∀ i j k, K i j → L i k → D j k)
    (len : Word (zero A) c w) (on₀ : OnLetters K w) (on₁ : OnLetters L w)
    (inj : ∀ {x y z}, D x z → D y z → x = y)
include left right pair₀ len on₀ on₁ inj

theorem bind_portion (tail : SameTail h h') (hosts : SameAddress D a h h')
    (len₀ : Word (zero A) d h) (len₁ : Word (zero A) d' h')
    (lim : Le a d) (lim' : Le a d') (p : Bind K a w h y) (q : Bind L a w h' z) :
    Word (zero A) c y ∧ Word (zero A) c z ∧ SameTail y z ∧ ∀ i, SameAddress D i y z := by
  rcases p with ⟨p,t⟩|⟨_,_,_,_,p,v,b₀⟩
  · have n := p.alphabet.plain q
    exact ⟨Transport.retains s t len left.low left.single on₀,
      Transport.retains s n len right.low right.single on₁,
      (SameTail.forward t).trans (SameTail.moved n),
      fun _ => SameAddress.parallel t n on₁ pair₀ on₀ inj⟩
  rcases q with ⟨q,_⟩|⟨_,_,_,_,q,v',b₁⟩
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q len
  have f := p.2.1
  have k := p.internal on₁
  have u := Transport.retains s v f.1 left.low left.single (p.internal on₀)
  have w' := Transport.retains s v' f.1 right.low right.single k
  have end₀ := (p.end_at s len).1
  obtain ⟨_,a₀,r₀⟩ := plug s u end₀ len₀ p.le lim
  obtain ⟨_,a₁,r₁⟩ := plug s w' end₀ len₁ p.le lim'
  obtain rfl := r₀.unique b₀
  obtain rfl := r₁.unique b₁
  obtain ⟨_,_,x,j,b⟩ := b₀
  obtain ⟨_,_,x',j',b'⟩ := b₁
  have o := lim.ord len₀.finish
  refine ⟨a₀,a₁,(((SameTail.forward v).trans (SameTail.moved v')).join
    (tail.restrict len₀ len₁ x x' o) j j').join (SameTail.refl _) b b',?_⟩
  intro i
  refine SameAddress.join (SameAddress.join
    (SameAddress.parallel v v' k pair₀ (p.internal on₀) inj)
    (hosts.restrict len₀ len₁ x x' o) j j') ?_ b b'
  obtain ⟨_,_,pr⟩ := p.2.2.1
  exact fun _ _ _ => iff_of_false (fun t => pr.no_addr t)
    (fun ⟨_,h,_⟩ => pr.no_addr h)

#print axioms bind_portion

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
