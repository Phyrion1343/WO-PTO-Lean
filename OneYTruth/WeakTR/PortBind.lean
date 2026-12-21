import OneYTruth.WeakTR.PortExactWindow

/-! Bind only the actual suffix of the external prefix. Internal pointers use the new numbering. -/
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

def Bind (D : Class₂ A) (e w h z : Obj A) :=
  (Plain w ∧ Transport Eq D w z) ∨
  ∃ r f g f', Window e w r f g ∧ Transport Eq D f f' ∧ Plug f' g h r e z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Window.internal (p : Window e w r f g) (q : OnLetters D w) :
    OnLetters D f := by
  intro i j x n
  obtain ⟨_,_,m⟩ := p.address.mpr
    (show Address f j x from ⟨_,_,n,(p.2.1.1.limits n).2.1,.inr rfl⟩)
  exact q _ _ _ m.1

theorem bind_word (l : WRel D) (v : Single D) (q : TemplateWord e w)
    (f : Word (zero A) d w) (y : OnLetters D w) (t : Word (zero A) b h) (k : Le e b) :
    ∃ z, Word (zero A) d z ∧ Bind D e w h z := by
  rcases q with p|⟨_,_,_,p⟩
  · obtain ⟨_,n,r⟩ := transport s (D:=Eq) (fun a b => Defined.arithmetic s (a.eq b))
      l (unchanged f.finish).single v f
    exact ⟨_,r.word f n (unchanged f.finish) v y,.inl ⟨p,r⟩⟩
  obtain ⟨_,n,r⟩ := transport s (D:=Eq) (fun a b => Defined.arithmetic s (a.eq b))
    l (unchanged p.2.1.1.finish).single v p.2.1.1
  have x := r.word p.2.1.1 n (unchanged p.2.1.1.finish) v (p.internal y)
  obtain ⟨_,u,z⟩ := plug s x (p.end_at s f).1 t p.le k
  exact ⟨_,u,.inr ⟨_,_,_,_,p,r,z⟩⟩

theorem Bind.unique (m : Word (zero A) d w) (p : Bind D e w h y) (q : Bind D e w h z) :
    y = z := by
  rcases p with ⟨p,u⟩|⟨_,_,_,_,p,v,k⟩ <;>
    rcases q with ⟨q,t⟩|⟨_,_,_,_,q,v',k'⟩
  · exact moved_unique u t
  · exact (p.no_formal q.arity).elim
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q m
  obtain rfl := moved_unique v v'
  exact k.unique k'

theorem Bind.facing (m : Word (zero A) d w) (u : Word (zero A) b h)
    (v : Word (zero A) b h') (k : Le e b) (c : Facing L h h')
    (p : Bind D e w h y) (q : Bind D e w h' z) : Facing L y z := by
  rcases p with ⟨p,t⟩|⟨_,_,_,_,p,t,r⟩ <;>
    rcases q with ⟨q,t'⟩|⟨_,_,_,_,q,t',r'⟩
  · obtain rfl := moved_unique t t'
    exact .refl _ _
  · exact (p.no_formal q.arity).elim
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q m
  obtain rfl := moved_unique t t'
  exact Facing.plug (.refl _ _) (.refl _ _) c u v k r r'

#print axioms Bind.facing
#print axioms bind_word
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
