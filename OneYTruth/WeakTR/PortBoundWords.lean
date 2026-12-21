import OneYTruth.WeakTR.PortGraftTables

/-! A template keeps its private tail and inserts the indicated absolute interval of the issuing word. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bind.closed {E : Class₂ A} (p : Bind D a w h z)
    (new : ∀ i j, D i j → ∃ k, E j k) (old : OnLetters E h) : OnLetters E z := by
  rcases p with ⟨_,q⟩|⟨_,_,_,_,v,t,_,_,r,b,l⟩
  · exact OnLetters.transported q new
  intro i j x m
  rcases (l _).mp m with m|m
  · rcases (b _).mp m with m|m
    · exact OnLetters.transported t new _ _ _ m
    obtain ⟨_,_,q,_⟩ := r.spec.mp m
    exact old _ _ _ q
  obtain ⟨_,k,y⟩ := v.2.2.1
  exact (y.no_addr ⟨_,_,m,(k.limits m).2.1,.inr rfl⟩).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.offsets {E : Class₂ A}
    (p : Transport Eq D w z) (q : Transport Eq K w z') (l : OnLetters D w)
    (r : OnLetters K w) (sg : Single E) (t : ∀ i j k, D i j → K i k → E j k) :
    Transport Eq E z z' := by
  intro v
  constructor
  · rintro h
    obtain ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,c⟩ := (q _).mp h
    obtain ⟨_,a⟩ := l.full m
    refine ⟨_,p.spec.mpr ⟨_,_,_,m,rfl,rfl,a⟩,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    rcases a with ⟨_,_,rfl,rfl,b⟩|⟨n,rfl⟩
    · obtain ⟨_,k,rfl⟩ := c.real
      exact .inl ⟨_,_,rfl,rfl,t _ _ _ b k⟩
    exact .inr ⟨n,c.off n⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,c⟩
  obtain ⟨_,_,_,m₀,rfl,rfl,a⟩ := p.spec.mp m
  refine q.spec.mpr ⟨_,_,_,m₀,rfl,rfl,?_⟩
  rcases a with ⟨i,_,rfl,rfl,b⟩|⟨n,rfl⟩
  · obtain ⟨_,k,rfl⟩ := c.real
    obtain ⟨_,v⟩ := r _ _ _ m₀
    obtain rfl := sg k (t _ _ _ b v)
    exact .inl ⟨_,_,rfl,rfl,v⟩
  exact .inr ⟨n,c.off n⟩

theorem Bind.rename {E : Class₂ A} (m : Word (zero A) d w)
    (p : Bind D a w h y) (q : Bind K a w h' z)
    (l : OnLetters D w) (r : OnLetters K w) (sg : Single E)
    (t : ∀ i j k, D i j → K i k → E j k) (b : Transport Eq E h h') :
    Transport Eq E y z := by
  rcases p with ⟨p,u⟩|⟨_,_,_,_,p,v,k⟩ <;>
    rcases q with ⟨q,t'⟩|⟨_,_,_,_,q,v',k'⟩
  · exact Transport.offsets u t' l r sg t
  · exact (p.no_formal q.arity).elim
  · exact (q.no_formal p.arity).elim
  obtain ⟨rfl,rfl,rfl⟩ := p.unique s q m
  obtain ⟨_,_,x,i,j⟩ := k
  obtain ⟨_,_,x',i',j'⟩ := k'
  obtain ⟨_,u,g⟩ := p.2.2.1
  exact Transport.join (Transport.join
    (Transport.offsets v v' (p.internal l) (p.internal r) sg t)
    (Transport.restrict b x x') i i') (PrivateTail.unchanged g u) j j'

#print axioms Bind.rename

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
