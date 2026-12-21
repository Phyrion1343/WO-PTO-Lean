import OneYTruth.WeakTR.PortIssue

/-! Finiteness in the ambient model. The order type of an internally finite address set is an internal natural number. -/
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

def Bound (f i : Obj A) := mem i (omega A) ∧ ∀ j, mem j f → mem j (omega A) → mem j i

theorem bound_low (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Bound (p τ) (q τ)) := by
  exact (Defined.and (Defined.arithmetic s (i₀.mem (Expr.const _ (omega A))))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (f₀.comp (m1.ground B))))
        (Defined.imp (Defined.arithmetic s (h1.mem (Expr.const _ (omega A))))
        (Defined.arithmetic s (h1.mem (i₀.comp (m1.ground B))))))))

theorem natural_bound (v : IsFinite f) : ∃ i, Bound f i := by
  let P (f : Obj A) := ∃ i, Bound f i
  have d : Wide P := by
    intro X Γ f u
    refine exObj s ?_
    intro Y Δ π m i l
    exact bound_low s (u.comp (m.ground B)) l
  refine SmallSet.induct s (S:=P) d ⟨zero A,full _ _,fun _ p => (SetTree.zero _ _ p).elim⟩ ?_ v
  rintro y x z ⟨i,h,l⟩ r
  by_cases t : mem x (omega A)
  · obtain ⟨j,k,a⟩ := Register.next_index t
    have o := member_ord (omega_ord _) h
    have w := member_ord (omega_ord _) a
    obtain ⟨b,q,p,m⟩ : ∃ b, mem b (omega A) ∧ Le i b ∧ Le j b := by
      rcases SetTree.Build.compare _ _ o w with u|u|u
      · exact ⟨_,a,.inl u,.inr rfl⟩
      · exact ⟨_,a,.inr u,.inr rfl⟩
      exact ⟨_,h,.inr rfl,.inl u⟩
    refine ⟨_,q,?_⟩
    intro c e u
    rcases (r _).mp e with m'|rfl
    · exact p.down (member_ord (omega_ord _) q) (l _ m' u)
    exact m.down (member_ord (omega_ord _) q) k.1
  exact ⟨i,h,fun j a b => l j (((r _).mp a).resolve_right (fun e => t (e ▸ b))) b⟩

theorem finite_ord (o : IsOrd a) (v : IsFinite a) : mem a (omega A) := by
  obtain ⟨i,h,k⟩ := natural_bound s v
  rcases SetTree.Build.compare _ _ o (member_ord (omega_ord _) h) with u|u|u
  · exact (omega_ord _).1 _ h _ u
  · exact u.symm ▸ h
  exact (SetTree.irrefl _ (k _ u h)).elim

omit [Nonempty R] in
theorem finite_num (p : mem a (omega A)) : IsFinite a := by
  let Q (i : Obj A) := mem i (omega A) → IsFinite i
  have l : Wide Q := fun h => (Defined.arithmetic s (h.mem (.const _ _))).imp
    (Defined.arithmetic s h.fin)
  refine Wide.induct s (P:=Q) l ?_ a p
  intro i ih n
  rcases at_zero (member_ord (omega_ord _) n) with h|h
  · exact h ▸ SmallSet.empty A
  obtain ⟨j,q⟩ := precedes n h
  exact SmallSet.add (ih _ q.1 ((omega_ord _).1 _ n _ q.1))
    (fun z => before_mem q (member_ord (omega_ord _) n) z)

theorem finite_type (p : Ordered d J) (w : Positions d J g t) (l : IsFinite d) :
    mem t (omega A) := by
  have e : WRel (lookup g) := fun x y => Defined.arithmetic s ((Expr.const _ g).entry x y)
  obtain ⟨r,y,f⟩ := SmallSet.finite_image s (J:=lookup g) e
    (fun _ _ _ a b => w.domain.single a b) l
  have eq : r = t := SetTree.ext fun z => (f z).trans ((exists_congr fun x =>
    and_iff_right_of_imp (fun h => w.domain.domain h)).trans (w.onto z).symm)
  exact finite_ord s (w.ordinal p) (eq ▸ y)

#print axioms finite_type
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
