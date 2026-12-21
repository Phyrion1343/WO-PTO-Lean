import OneYTruth.WeakTR.PortTwin

/-! Synchronized layouts use the same origins even where the actual renaming fixes the prefix. -/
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

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

omit lg in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockMap.injective (p : D i w) (q : D j w) (m : mem i u) (n : mem j u) :
    i = j := by
  rcases SetTree.Build.compare _ _ (member_ord sm.ord m) (member_ord sm.ord n)
    with l|l|l
  · exact (SetTree.irrefl _ ((win.lt p q).mp l)).elim
  · exact l
  exact (SetTree.irrefl _ ((win.lt q p).mp l)).elim

omit lg in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockMap.le (p : D i w) (m : mem i u) :
    Le x i ↔ Le x' w := by
  constructor
  · rintro (q|rfl)
    · exact .inl ((win.lt win.cut p).mp q)
    exact .inr (win.single win.cut p)
  rintro (q|rfl)
  · exact .inl ((win.lt win.cut p).mpr q)
  exact .inr (win.injective sm win.cut p sm.first m)

omit [Nonempty R] in
theorem Twin.copy (p : D i j) (t : Image h k i v) (r : Image h' k j w) :
    Twin D g g' v w := by
  obtain ⟨_,m,l⟩ := (sm.eq _ _ _).mp t
  rcases l with ⟨q,rfl⟩|⟨q,u⟩
  · have v := (win.lt p win.cut).mp q
    have eq := lg.single _ r (lg.fixed ((lg.eq _ _ _).mp r).1 v)
    subst w
    exact ⟨_,_,_,sm.initial s m,lg.initial s (win.into p m),p⟩
  exact ⟨_,_,_,u,lg.block r ((win.le sm p m).mp q),p⟩

omit [Nonempty R] in
theorem Twin.forward (p : D i j) (t : Image h k i v) (b : Twin D g g' v w) :
    Image h' k j w := by
  obtain ⟨l,m,_⟩ := (sm.eq _ _ _).mp t
  obtain ⟨_,q⟩ := lg.full l (win.into p m)
  exact Twin.single sm lg win (Twin.copy s sm lg win p t q) b ▸ q

omit [Nonempty R] in
theorem Twin.reverse (p : D i j) (r : Image h' k j w) (b : Twin D g g' v w)
    (m : mem i u) : Image h k i v := by
  obtain ⟨z,t⟩ := sm.full ((lg.eq _ _ _).mp r).1 m
  have a := Twin.copy s sm lg win p t r
  have v₀ := member_ord (member_ord (omega_ord _) sm.size) (Twin.ends sm lg b).1
  have z₀ := member_ord (member_ord (omega_ord _) sm.size) (Twin.ends sm lg a).1
  rcases SetTree.Build.compare _ _ v₀ z₀ with q|q|q
  · exact (SetTree.irrefl _ ((Twin.lt sm lg win b a).mp q)).elim
  · exact q.symm ▸ t
  exact (SetTree.irrefl _ ((Twin.lt sm lg win a b).mp q)).elim

omit [Nonempty R] in
theorem Twin.initial (p : D i j) (m : mem i u) : Twin D g g' i j :=
  ⟨_,_,_,sm.initial s m,lg.initial s (win.into p m),p⟩

#print axioms Twin.forward
#print axioms Twin.reverse

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
