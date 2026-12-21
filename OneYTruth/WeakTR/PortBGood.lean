import OneYTruth.WeakTR.PortBComparison

/-! Part B of the joint induction, including the entire pure-star subinduction for side words. -/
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
theorem Decode.fromB (p : Decode d (installed t (replyB r e x)) y) : MakeB t d r e x y := by
  rcases p with ⟨_,⟨eq,_⟩|⟨_,_,_,eq,_⟩|⟨_,_,_,eq,_,q⟩⟩
  · exact (tag₁₂ A (pair_split (pair_split eq).2).1).elim
  · exact (tag₀₁ A (pair_split (pair_split eq).2).1.symm).elim
  obtain ⟨rfl,u⟩ := pair_split eq
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj (pair_split u).2
  exact q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Decode.fromA (p : Decode d (installed t (replyA r x)) y) :
    ∃ b, WordAt b d r b ∧ mem r b ∧ CeilingAt t b ∧ Saves b x ∧ MakeA t b d r x y := by
  rcases p with ⟨_,⟨eq,_⟩|⟨_,_,_,eq,q⟩|⟨_,_,_,eq,_⟩⟩
  · exact (tag₀₂ A (pair_split (pair_split eq).2).1).elim
  · obtain ⟨rfl,u⟩ := pair_split eq
    obtain ⟨rfl,rfl⟩ := pair_split (pair_split u).2
    exact ⟨_,q⟩
  exact (tag₀₁ A (pair_split (pair_split eq).2).1).elim

variable (bk : Directory s a J)
include bk

theorem Directory.prior (d : Obj A) : WRel (prior J d) :=
  fun i x => (Defined.arithmetic s (i.mem (.const _ d))).and (bk.wide s i x)

theorem goodB (ba : mem b a) (n : WordAt b d r e) (x₀ : J e x)
    (ih : Accepted (Endorsed J) t d r e) :
    Endorsed J d (installed t (replyB r e x)) := by
  intro y q
  have v := q.fromB
  have ea := n.2.2.2.2.up (Rules.Book.dom bk) ba
  have da := (n.2.2.1.chain n.2.2.2.1 n.right).up (Rules.Book.dom bk) ea
  refine (bk.entry s da).mpr ⟨v.template,?_⟩
  intro bad
  exact ((bk.entry s ea).mp x₀).2
    (transfer_bad s (primary_pays n ih) (primary_low s _ _ _ _) (primary_off _ _ _ _)
      (bk.prior s _) (bk.prior s _) (v.compare s) bad)

variable (ba : mem b a) (closed : Frozen K J b scene top good lib) (tab : Archive b good lib t)
include ba closed tab

theorem goodStars (n : WordAt b d d e) : Accepted (Endorsed J) t d d e := by
  apply stars s tab (endorsed s (J:=J) (bk.wide s)) _ n
  intro d e h ih x l
  exact goodB s bk ba h (((closed.entries _ _).mp l).2.2) ih

#print axioms goodB
#print axioms goodStars

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
