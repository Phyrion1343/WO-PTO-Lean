import OneYTruth.WeakTR.PortMirrorLower

/-! The two positions of the real prefix relative to the left end of a frozen star slice. -/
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

theorem Substitute.mirror (rel : Reflects D lib base h h')
    (o : IsOrd base) (len₀ : Word (zero A) d h) (len₁ : Word (zero A) d h')
    (lim : Le a d) (seg : OldSegment base h' v m a) (ma : Le m a)
    (hw : Word (zero A) a t) (seal₀ : Sealed lib m v a t) (sub : Substitute a w t w')
    (p : Bind K m w' h y) (q : Bind L a w h' z) :
    Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects D lib base y z := by
  rcases sub with ⟨a,rfl⟩|⟨i,f,g,w₀,t₀⟩
  · exact a.mirror s left right pair₀ len on₀ on₁ p q
  rcases q with ⟨q,_⟩|⟨_,_,_,_,q,v',b₁⟩
  · exact (q.no_formal w₀.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := w₀.unique s q len
  have fr := w₀.2.1
  have k := w₀.internal on₁
  have fw' := Transport.retains s v' fr.1 right.low right.single k
  have tail := (w₀.end_at s len).1
  obtain ⟨_,a₁,r₁⟩ := plug s fw' tail len₁ w₀.le lim
  obtain rfl := b₁.unique r₁
  obtain ⟨_,zw,q₀⟩ := plug s fr.1 tail hw w₀.le (.inr rfl)
  obtain rfl := t₀.unique q₀
  obtain ⟨_,u,tr⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    left.low (unchanged fr.1.finish).single left.single fr.1
  have fw := tr.word fr.1 u (unchanged fr.1.finish) left.single (w₀.internal on₀)
  have internal := fr.mapped v' k off
  obtain ⟨_,_,_,join₀,join₁⟩ := id b₁
  have old := Transport.paired (lib:=lib) (base:=base)
    (fun i z m => .inl (fr.2 i z m)) fr.1 tr v' k pair₀
    (fun _ b => (join₁ _).mpr (.inl ((join₀ _).mpr (.inl b))))
  obtain ⟨_,_,pr⟩ := w₀.2.2.1
  have rest := AllPrivate.reflects (D:=D) (t:=lib) (b:=base) pr tail
    (fun _ b => (join₁ _).mpr (.inr b))
  rcases SetTree.Build.compare _ _ fr.1.finish (ma.ord hw.finish) with lt|le
  · obtain ⟨_,sw,vs,vv,j₀⟩ := seal₀.smallWindow s hw lt fr w₀.2.2.1 t₀
    obtain ⟨_,yw,y₀⟩ := plug s fw (sw.end_at s zw).1 len₀ (.inl lt) (ma.chain lim len₀.finish)
    obtain rfl := p.unique s zw (.inr ⟨_,_,_,_,sw,tr,y₀⟩)
    have seg₀ : Reflects D lib base vs z := by
      intro x y v r
      obtain ⟨rfl,rfl,rfl⟩ := vv.segment r
      have pos := (vv.1.limits r).2.1
      exact .inr (.inr (.inr ⟨_,rfl,seg.bound len₁ lim fw' tail b₁ pos
        ⟨.inr rfl,.inl lt,.inl rfl⟩ internal⟩))
    exact ⟨yw,a₁,Reflects.clipped_plug rel len₀ len₁ o lim ma seg.2.2.2.2.2.1 fw'
      tail a₁ b₁ y₀ (.inl lt) internal old (Reflects.join seg₀ rest j₀)⟩
  have mi : Le m i := le.symm.imp id Eq.symm
  obtain ⟨_,vv,_,j₀,j₁,priv⟩ := seal₀.largeFront s mi fr w₀.2.2.1 t₀ w₀.1
  obtain ⟨_,back,b⟩ := join s vv.1 tail
  obtain rfl := j₀.unique b
  obtain ⟨_,yw,j₂⟩ := join s fw back
  have pos := mi.down fr.1.finish seg.2.2.2.1
  have ty := Transport.join tr (PrivateTail.unchanged (AllPrivate.joined
    (Uniform.priv vv) pr b) back) j₁ j₂
  obtain rfl := p.unique s zw (.inl ⟨⟨_,_,_,pos,fr,priv,j₁⟩,ty⟩)
  exact ⟨yw,a₁,Reflects.join old (Reflects.join (Reflects.segment vv
    (seg.bound len₁ lim fw' tail b₁ w₀.1 ⟨mi,.inr rfl,.inr rfl⟩ internal)) rest b) j₂⟩

#print axioms Substitute.mirror

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
