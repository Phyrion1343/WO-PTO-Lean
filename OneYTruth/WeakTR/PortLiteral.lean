import OneYTruth.WeakTR.PortReindex

/-! Retaining at most d positions of a direct sealed word gives exactly the original formal segments. -/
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


def FormalPrefix (w a : Obj A) :=
  ∀ i, InPort i a → ∃ e, Le a e ∧ Part w i (zero A) e (formal A)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.initial (p : Sealed t d r b w) (q : Le a d) (o : IsOrd d) :
    FormalPrefix w a :=
  fun _ h => ⟨_,q,p.front ⟨h.1,Le.chain h.2 q o⟩⟩

theorem FormalPrefix.cut (p : FormalPrefix w a) (q : Word (zero A) b w)
    (n : mem r a) (l : Le a b) (v : Restrict w r a g) : Uniform r a (formal A) g := by
  have k := l.ord q.finish
  have h := (at_zero (member_ord k n)).symm
  obtain ⟨_,m,t⟩ := restrict s q h (.inl n) l
  obtain rfl := v.unique t
  refine ⟨m,?_⟩
  intro i u
  obtain ⟨e,c,y⟩ := p i (between k h (.inr rfl) u)
  exact ⟨v.spec.mpr ⟨_,_,y.1,⟨h,.inr rfl,.inr rfl⟩,⟨c,.inr rfl,.inr rfl⟩,n⟩,u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.join (v : Transport D K f f') (q : Transport D K g g')
    (p : Join f g w) (h : Join f' g' z) : Transport D K w z := by
  intro y
  rw [h,v,q]
  constructor
  · rintro (⟨_,m,n⟩|⟨_,m,n⟩)
    · exact ⟨_,(p _).mpr (.inl m),n⟩
    exact ⟨_,(p _).mpr (.inr m),n⟩
  rintro ⟨_,m,n⟩
  exact ((p _).mp m).imp (fun t => ⟨_,t,n⟩) (fun t => ⟨_,t,n⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Uniform.noReal (p : Uniform r a (formal A) g) : NoReal g := by
  rintro i y k
  exact Outside.ne (.inl rfl) _ (uniform_letter p k).symm

theorem Bind.literal (p : Bind D a v w z) (h : FormalPrefix w a)
    (q : Word (zero A) b w) (l : Le a b) :
    Transport Eq D v z := by
  rcases p with ⟨_,r⟩|⟨_,_,_,_,⟨n,k,⟨_,u,g⟩,h₀,y,_,_,t,j,m⟩,r,v₂,_,x,c,f⟩
  · exact r
  have v₀ := h.cut s q n l x
  have v₁ := FormalPrefix.cut s (w:=h₀) (a:=a) (fun _ h => ⟨_,.inr rfl,y.2 _ h⟩) y.1 n (.inr rfl) t
  obtain rfl := v₀.unique v₁
  have y₀ : Transport Eq D v₂ v₂ := by
    have p := v₀.1
    have nr := v₀.noReal
    intro z
    have off {a b x} (m : mem (triple a b x) v₂) (i) : x ≠ Addr i := by
      rintro rfl
      exact nr _ _ ⟨_,_,m,(p.limits m).2.1,.inr rfl⟩
    constructor
    · intro h
      obtain ⟨_,_,_,rfl,_⟩ := p.bounded _ h
      exact ⟨_,h,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inr ⟨off h,rfl⟩⟩
    rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
    rw [t.off (off m)]
    exact m
  exact Transport.join (Transport.join r y₀ j c) (PrivateTail.unchanged g u) m f

#print axioms Bind.literal

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
