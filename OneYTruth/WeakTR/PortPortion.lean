import OneYTruth.WeakTR.PortTailLaws

/-! Exact alignment of a prefix supplied to a template, keeping private segment boundaries. -/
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

def SameAddress (D : Class₂ A) (i h v : Obj A) :=
  ∀ j, Le j i → ∀ y, Address h j y ↔ ∃ x, Address v j x ∧ D y x

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem SameAddress.moved (p : Transport Eq D h v)
    (on₀ : OnLetters D h) (inj : ∀ {x y z}, D x z → D y z → x = y) :
    SameAddress D i h v := by
  intro j _ y
  constructor
  · rintro ⟨_,_,k,l⟩
    obtain ⟨_,q⟩ := on₀ _ _ _ k
    exact ⟨_,Transport.send p q ⟨_,_,k,l⟩,q⟩
  rintro ⟨_,a,r⟩
  obtain ⟨_,t,n⟩ := Transport.pull p a
  obtain rfl := inj r n
  exact t

theorem SameAddress.parallel {E : Class₂ A} (p : Transport Eq D w h)
    (q : Transport Eq K w v) (on₀ : OnLetters K w)
    (t : ∀ i j k, D i j → K i k → E j k)
    (on₁ : OnLetters D w) (inj : ∀ {x y z}, E x z → E y z → x = y) :
    SameAddress E i h v := by
  intro j _ y
  constructor
  · intro h
    obtain ⟨u,⟨_,_,m,n⟩,d⟩ := Transport.pull p h
    obtain ⟨_,r⟩ := on₀ _ _ _ m
    exact ⟨_,Transport.send q r ⟨_,_,m,n⟩,t _ _ _ d r⟩
  rintro ⟨_,a,r⟩
  obtain ⟨_,⟨_,_,m,n⟩,d⟩ := Transport.pull q a
  obtain ⟨_,e⟩ := on₁ _ _ _ m
  obtain rfl := inj r (t _ _ _ e d)
  exact Transport.send p e ⟨_,_,m,n⟩

theorem SameAddress.join (a : SameAddress D i f f') (b : SameAddress D i g g')
    (p : Join f g w) (q : Join f' g' w') : SameAddress D i w w' := by
  intro j n y
  unfold Address
  rw [p.read]
  constructor
  · rintro (u|u)
    · obtain ⟨_,v,r⟩ := (a _ n _).mp u
      exact ⟨_,q.read.mpr (.inl v),r⟩
    obtain ⟨_,v,r⟩ := (b _ n _).mp u
    exact ⟨_,q.read.mpr (.inr v),r⟩
  rintro ⟨_,v,r⟩
  exact (q.read.mp v).imp (fun h => (a _ n _).mpr ⟨_,h,r⟩)
    (fun h => (b _ n _).mpr ⟨_,h,r⟩)

theorem SameAddress.restrict (a : SameAddress D k w w') (p : Word (zero A) d w)
    (q : Word (zero A) d' w') (r : Restrict w m k f) (t : Restrict w' m k f')
    (o : IsOrd k) : SameAddress D i f f' := by
  intro j _ y
  constructor
  · intro h
    obtain ⟨u,v⟩ := (r.at_pos p o).mp h
    obtain ⟨_,l,n⟩ := (a _ u.2 _).mp v
    exact ⟨_,(t.at_pos q o).mpr ⟨u,l⟩,n⟩
  rintro ⟨_,h,n⟩
  obtain ⟨u,l⟩ := (t.at_pos q o).mp h
  exact (r.at_pos p o).mpr ⟨u,(a _ u.2 _).mpr ⟨_,l,n⟩⟩
end

#print axioms SameAddress.parallel
#print axioms SameAddress.restrict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
