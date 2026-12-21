import OneYTruth.WeakTR.PortMovedWord

/-! Internal ordinal sums used for the shift c + s + η of §1.4. The first summand is literally an initial segment, and there are no unnamed points in the second. -/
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

def SumRows (a b z : Obj A) :=
  (∃ i, z = pair (zero A) i ∧ mem i a) ∨ (∃ j, z = pair (tag₁ A) j ∧ mem j b)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Ordered.suborder (p : Ordered u J) (sub : ∀ z, mem z d → mem z u) :
    Ordered d J :=
  ⟨p.low,fun x l => p.irr x (sub x l),fun _ _ i j => p.cmp _ _ (sub _ i) (sub _ j),
    fun _ _ _ i j k => p.trans _ _ _ (sub _ i) (sub _ j) (sub _ k),
    fun _ h => p.least _ (fun _ l => sub _ (h _ l))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem z_one (A : Numbers B) : mem (zero A) (tag₁ A) :=
  (SetTree.successor _ _ _).mpr (.inr rfl)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem one_two (A : Numbers B) : mem (tag₁ A) (tag₂ A) :=
  (SetTree.successor _ _ _).mpr (.inr rfl)

theorem sum_rows (o : IsOrd a) (p : IsOrd b) :
    ∃ d, (∀ z, mem z d ↔ SumRows a b z) ∧ Ordered d Precedes := by
  obtain ⟨e,u,r,t⟩ : ∃ e, IsOrd e ∧ Le a e ∧ Le b e := by
    rcases SetTree.Build.compare _ _ o p with h|rfl|h
    · exact ⟨_,p,.inl h,.inr rfl⟩
    · exact ⟨_,p,.inr rfl,.inr rfl⟩
    exact ⟨_,o,.inr rfl,.inl h⟩
  have l : IsOrd (tag₂ A) := member_ord (omega_ord _) (full _ _)
  obtain ⟨f,y⟩ := rows s (tag₂ A) e
  have v := ordered_product s l u y
  have w : Wide (SumRows a b) := by
    intro X Γ z m
    refine (exObj s ?_).or (exObj s ?_)
    · intro Y Δ π n i h
      exact Defined.arithmetic s (((m.comp (n.ground B)).eq
        ((Expr.const _ (zero A)).pair h)).and (h.mem (.const _ a)))
    intro Y Δ π n j h
    exact Defined.arithmetic s (((m.comp (n.ground B)).eq
      ((Expr.const _ (tag₁ A)).pair h)).and (h.mem (.const _ b)))
  obtain ⟨d,k⟩ := Wide.separate s (P:=SumRows a b) w f
  refine ⟨d,fun z => (k _).trans (and_iff_right_of_imp ?_),
    Ordered.suborder v (fun _ h => ((k _).mp h).1)⟩
  rintro (⟨i,rfl,m⟩|⟨j,rfl,m⟩)
  · exact (y _).mpr ⟨_,_,rfl,l.1 _ (one_two A) _ (z_one A),r.down u m⟩
  exact (y _).mpr ⟨_,_,rfl,one_two A,t.down u m⟩

structure SumScale (a b g t : Obj A) : Prop where
  ord : IsOrd t
  start : Le a t
  total : ∀ i, mem i b → ∃ x, lookup g (pair (tag₁ A) i) x
  bound : ∀ ⦃i x⦄, lookup g (pair (tag₁ A) i) x → mem i b ∧ Le a x ∧ mem x t
  single : ∀ ⦃i x y⦄, lookup g (pair (tag₁ A) i) x → lookup g (pair (tag₁ A) i) y → x = y
  less : ∀ ⦃i j x y⦄, lookup g (pair (tag₁ A) i) x → lookup g (pair (tag₁ A) j) y →
    (mem x y ↔ mem i j)
  onto : ∀ x, Le a x → mem x t → ∃ i, lookup g (pair (tag₁ A) i) x

#print axioms sum_rows
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
