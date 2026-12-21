import OneYTruth.WeakTR.PortCertificates

/-! Finite lists of segments and of forest vertices have the model's own finite lengths. Low induction on such sets permits class parameters. -/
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

namespace SmallSet
open SetTree (IsFinite Adjoin Image)
variable {r m : Obj A} {α β γ δ : X → Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem empty (A : Numbers B) : IsFinite (zero A) := by
  refine ⟨_,zero A,(SetTree.finite _).mpr (full _ A.raw.zero),
    ⟨fun z h => (SetTree.zero _ _ h).elim,fun z h => (SetTree.zero _ _ h).elim⟩,?_⟩
  intro y
  exact iff_of_false (SetTree.zero _ _) (fun ⟨_,p⟩ => SetTree.zero _ _ (SetTree.entry_iff.mp p))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem add (h : IsFinite a) (p : Adjoin a x b) : IsFinite b := by
  obtain ⟨n,f,m,u,r⟩ := h
  have v : Register.Word b f :=
    ⟨n,m,u,fun _ _ l => (p _).mpr (.inl ((r _).mpr ⟨_,l⟩))⟩
  obtain ⟨g,⟨n',k,w,_⟩,i,_,_,⟨z,l,q⟩,t⟩ := SetTree.append v ((p _).mpr (.inr rfl))
  refine ⟨_,g,k,w,?_⟩
  intro y
  refine (p y).trans ?_
  refine (or_congr (r y) Iff.rfl).trans ?_
  constructor
  · rintro (⟨j,z,d,h⟩|rfl)
    · exact ⟨j,z,(t _).mpr (.inl d),h⟩
    exact ⟨_,z,l,q⟩
  rintro ⟨j,z,u,h⟩
  rcases (t _).mp u with v|v
  · exact .inl ⟨_,_,v,h⟩
  exact .inr (h.injective v).2

theorem induct (d₀ : Wide S) (e : S (zero A))
    (a₀ : ∀ y x z, S y → Adjoin y x z → S z)
    (h : IsFinite a) : S a := by
  obtain ⟨i,f,t,g,u⟩ := h
  obtain ⟨n,rfl⟩ := (numbers _ _).mp ((SetTree.finite _).mp t)
  let P (k : Obj A) := mem (num A n) k ∨ ∃ y, Image f k y ∧ S y
  have l : Wide P := by
    intro X Γ k v
    refine (Defined.arithmetic s ((Expr.const _ _).mem v)).or (exObj s ?_)
    intro Y Δ π m y o
    exact (Defined.arithmetic s ((Expr.const _ f).image (v.comp (m.ground B)) o)).and (d₀ o)
  have r : ∀ j, P (num A j) := by
    refine numInd s A (test s (Q:=P) (F:=fun j => num A j) ?_ l)
      (.inr ⟨zero A,?_,e⟩) ?_
    · exact of_graph s (fun t u => Defined.arithmetic s ((Expr.num A t).eq u))
    · exact fun z => iff_of_false (SetTree.zero _ _) (fun ⟨_,p,_⟩ => SetTree.zero _ _ p)
    intro j ih
    by_cases b : mem (num A n) (num A (A.raw.S j))
    · exact .inl b
    have v := (SetTree.lt_num A _ _).mpr
      ((A.succ j n).mp (fun t => b ((SetTree.lt_num A _ _).mpr t)))
    obtain ⟨y,k,o⟩ := ih.resolve_left (fun a =>
      SetTree.irrefl _ ((member_ord (omega_ord A) (full A n)).1 _ v _ a))
    obtain ⟨x,h,_⟩ := g.2 _ v
    obtain ⟨z,w⟩ := SetTree.adjoin y x
    refine .inr ⟨z,?_,a₀ _ _ _ o w⟩
    intro a
    rw [w,k]
    constructor
    · rintro (⟨i,p,b⟩|rfl)
      · exact ⟨_,(SetTree.successor _ _ _).mpr (.inl p),b⟩
      exact ⟨_,(SetTree.successor _ _ _).mpr (.inr rfl),h⟩
    rintro ⟨i,p,b⟩
    rcases (SetTree.successor _ _ _).mp p with p|rfl
    · exact .inl ⟨_,p,b⟩
    exact .inr (g.single b h)
  obtain ⟨y,v,w⟩ := (r n).resolve_left (SetTree.irrefl _)
  have m : y = a := SetTree.ext fun z =>
    (v z).trans ((exists_congr fun _ =>
      and_iff_right_of_imp (fun l => g.domain l)).trans (u z).symm)
  exact m ▸ w

#print axioms induct
#print axioms add
end SmallSet
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
