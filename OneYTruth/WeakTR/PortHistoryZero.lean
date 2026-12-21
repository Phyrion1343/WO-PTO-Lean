import OneYTruth.WeakTR.PortHistoryPush

/-! Place the empty register strictly before every nonempty history in the sum. Empty means that the final hidden sibling has exited. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

def PriorTo (K : Class₂ A) (f g : Obj A) := g ≠ zero A ∧ (f = zero A ∨ Ahead K f g)
def Entry (J : Class₂ A) (d f : Obj A) := f = zero A ∨ Legal J d f

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Legal.nonempty (p : Legal J d f) : f ≠ zero A := by
  obtain ⟨_,_,_,t,_⟩ := p
  rintro rfl
  exact SetTree.zero _ _ (SetTree.entry_iff.mp t)

theorem zero_history (k : WRel J) (o : Ordered d K) :
    ∃ b, (∀ f, mem f b ↔ Entry J d f) ∧ Ordered b (PriorTo K) := by
  obtain ⟨a,h⟩ := histories s d k
  have p := history_order s k o h
  obtain ⟨b,u⟩ := SetTree.adjoin a (zero A)
  have v (f) : mem f b ↔ Entry J d f := (u f).trans ((or_congr (h _) Iff.rfl).trans or_comm)
  have q (f) (l : mem f b) (e : f ≠ zero A) : mem f a := ((u _).mp l).resolve_right e
  refine ⟨b,v,?_,?_,?_,?_,?_⟩
  · intro X Γ x y r t
    exact (Defined.arithmetic s (t.eq (.const _ (zero A)))).neg.and
      ((Defined.arithmetic s (r.eq (.const _ (zero A)))).or (p.low r t))
  · rintro f m ⟨t,r⟩
    exact p.irr _ (q _ m t) (r.resolve_left t)
  · intro f g l m
    by_cases y : g = zero A
    · by_cases x : f = zero A
      · exact .inr (.inl (x.trans y.symm))
      exact .inr (.inr ⟨x,.inl y⟩)
    by_cases x : f = zero A
    · exact .inl ⟨y,.inl x⟩
    exact (p.cmp _ _ (q _ l x) (q _ m y)).imp (fun r => ⟨y,.inr r⟩)
      (Or.imp_right fun r => ⟨x,.inr r⟩)
  · rintro f g z l m n ⟨y,w⟩ ⟨t,u⟩
    refine ⟨t,?_⟩
    by_cases x : f = zero A
    · exact .inl x
    exact .inr (p.trans _ _ _ (q _ l x) (q _ m y) (q _ n t)
      (w.resolve_left x) (u.resolve_left y))
  intro c l m
  by_cases z : mem (zero A) c
  · exact ⟨_,z,fun _ _ a => a.1 rfl⟩
  obtain ⟨f,r,e⟩ := p.least c (fun x v => q x (l _ v) (fun h => z (h ▸ v))) m
  exact ⟨f,r,fun x v t => e _ v (t.2.resolve_left (fun h => z (h ▸ v)))⟩

structure Index (J K : Class₂ A) (d b g t : Obj A) : Prop where
  valid : ∀ f, mem f b ↔ Entry J d f
  ordered : Ordered b (PriorTo K)
  pos : Positions b (PriorTo K) g t

theorem index (k : WRel J) (d : Obj A) : ∃ K b g t, Index J K d b g t := by
  obtain ⟨K,o⟩ := alphabet s d
  obtain ⟨b,v,l⟩ := zero_history s k o
  obtain ⟨g,t,u⟩ := l.positions s
  exact ⟨K,b,g,t,v,l,u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Index.empty (p : Index J K d b g t) :
    lookup g (zero A) (zero A) ∧ mem (zero A) t := by
  obtain ⟨v,q,u⟩ := p.pos.at_point ((p.valid _).mpr (.inl rfl))
  have e : v = zero A := by
    apply SetTree.ext
    intro i
    refine iff_of_false (fun r => ?_) (SetTree.zero _ _)
    obtain ⟨_,_,l,_⟩ := (p.pos.predecessors _ _ q _).mp r
    exact l.1 rfl
  subst v
  exact ⟨q,u⟩

#print axioms index
#print axioms Index.empty
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
