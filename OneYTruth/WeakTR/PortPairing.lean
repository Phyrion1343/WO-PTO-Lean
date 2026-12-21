import OneYTruth.WeakTR.PortStars

/-! §3.1. Marking of the principal interval and the non-root frozen stars. Zero is reserved for the latter and is never the pivot of the principal interval. -/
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

def Corresponds (b t d r e i x y : Obj A) :=
  (x = star A ∧ y = formal A ∧ Le i d) ∨
  ((x = formal A ∨ x = star A) ∧ y = privateName t r ∧ Span d e i) ∨
  (x = star A ∧ y = privateName t (zero A) ∧ Le i b)

def Change (b t d r e i z : Obj A) :=
  ∃ x y, z = pair x y ∧ Corresponds b t d r e i x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem change_iff : Change b t d r e i (pair x y) ↔ Corresponds b t d r e i x y := by
  constructor
  · rintro ⟨x',y',h,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split h
    exact l
  exact fun h => ⟨_,_,rfl,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem change_off (b t d r e : Obj A) : OffReal (Change b t d r e) := by
  intro i x y h u
  rcases change_iff.mp h with ⟨rfl,rfl,_⟩|⟨a,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨Outside.ne (.inr (.inl rfl)) _,Outside.ne (.inl rfl) _⟩
  · exact ⟨Outside.ne (a.imp id Or.inl) _,private_ne _ _ _⟩
  exact ⟨Outside.ne (.inr (.inl rfl)) _,private_ne _ _ _⟩

def Letters (f i : Obj A) := AtPos f i (formal A) ∨ AtPos f i (star A)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Change.letters (h : Change b t d r e i (pair x y)) (v : AtPos f i x) :
    Letters f i := by
  rcases change_iff.mp h with ⟨rfl,_⟩|⟨k,_⟩|⟨rfl,_⟩
  · exact .inr v
  · rcases k with rfl|rfl
    · exact .inl v
    exact .inr v
  exact .inr v

variable (w : WordAt b d r e) (p₀ : Word (zero A) u f) (q₀ : Word (zero A) u g)
    (c₀ : Facing (Change b t d r e) f g)
include p₀ q₀ c₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.external (h : External J g j k z) : External J f j k z := by
  refine ⟨?_,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  · rcases h.1 with a|a
    · obtain ⟨x,v,l|l⟩ := c₀.read a
      · exact .inl (l ▸ v)
      exact l.letters v
    obtain ⟨x,v,l|l⟩ := c₀.read a
    · exact .inr (l ▸ v)
    exact l.letters v
  exact fun i x h₀ => h.2.2.2.1 _ _ ((c₀.address (change_off _ _ _ _ _) p₀ q₀).mp h₀)

omit p₀ q₀ c₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem lower_bound (o : IsOrd d) (v : IsOrd k) (l : mem m k)
    (q : ∀ i, Span m k i → mem d i) : Le d m := by
  rcases SetTree.Build.compare _ _ o (member_ord v l) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (SetTree.irrefl _ (q _ ⟨h,.inl (q k ⟨l,.inr rfl⟩)⟩)).elim

#print axioms Facing.external
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
