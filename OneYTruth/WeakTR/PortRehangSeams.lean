import OneYTruth.WeakTR.PortRehangCopies

/-! Exact alignment of all subsequent root seams. Only the first occurrence of the root has a new word. -/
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

variable {t' : Obj A}

variable (p₀' : Rehang u a a' b b' g g' e e' h h')
    (data₀ : Input f d (zero A) u j a t) (data₁ : Input f d (zero A) u j a' t')
    (z₀ : Exact (ValueAt f g h t (zero A) u) e W₀)
    (z₁ : Exact (ValueAt f g' h' t' (zero A) u) e' W₁)
    (del : Tail t t')
include p₀' data₀ data₁ z₀ z₁

omit p₀' data₀ data₁ z₀ z₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.seam_at (l : mem (zero A) k) (q : Column f h t (zero A) u k (zero A) w) :
    ∃ i m, Register.Later i k ∧ lookup t k m ∧ SeamWord f h (zero A) u i m w := by
  rcases q with ⟨rfl,_⟩|⟨_,⟨n,_⟩|⟨_,c⟩⟩
  · exact (SetTree.irrefl _ l).elim
  · exact (n rfl).elim
  exact c

omit s [Nonempty N] [Nonempty R] [Nonempty O] data₁ in
include del in
theorem Rehang.next (l : Register.Later k k') (n : mem (zero A) k)
    (p : lookup g' (pair k (zero A)) y) (q : lookup g (pair k' (zero A)) z)
    (v₀ : lookup W₀ z w) (v₁ : lookup W₁ y v) :
    Transport Eq (Hang g g') v w := by
  have m := (p₀'.large.coordinates q).1
  have k₀ := m.ord p₀'.large.count
  have n' := k₀.1 _ l.1 _ n
  obtain ⟨i,b,h,v,t⟩ := seam_at n' ((assembled p₀'.large z₀ q).mp v₀)
  obtain ⟨i',b',h',v',t'⟩ := seam_at n ((assembled p₀'.small z₁ p).mp v₁)
  obtain rfl := before_eq l h
  obtain ⟨_,s,u,w⟩ := (del _ _).mp v'
  have u₀ := (data₀.cuts.at_index w).1
  obtain rfl := later_same l u k₀ (Le.ord u₀.2 p₀'.large.count)
  obtain rfl := data₀.cuts.2.2.2 v w
  exact p₀'.seam data₀ h' (.inl (m.down p₀'.large.count l.1)) t t'

include del in
theorem Rehang.words (l : Hang g g' y z) (n : y ≠ zero A)
    (v₀ : lookup W₀ z w) (v₁ : lookup W₁ y v) :
    Transport Eq (Hang g g') v w := by
  obtain ⟨k,k',i,h,q,r⟩ := l
  by_cases g : i = zero A
  · subst i
    rcases at_zero ((p₀'.small.coordinates q).1.ord p₀'.small.count) with rfl|m
    · exact (n (p₀'.small.pos.domain.single q (p₀'.small.initial s p₀'.small.first))).elim
    exact p₀'.next data₀ z₀ z₁ del h m q r v₀ v₁
  exact p₀'.ordinary s data₀ data₁ z₀ z₁ h g q r v₀ v₁

#print axioms Rehang.words
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
