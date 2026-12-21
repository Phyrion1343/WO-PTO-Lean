import OneYTruth.WeakTR.ObjectRecursion

/-! Internal object-valued sequences, indexed by model naturals. The graph criterion allows induction with arbitrary fixed class parameters. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

variable {F G : N → Obj A}

theorem of_graph (d : WPredicate (fun i y => F i = y)) : Indexed F := by
  obtain ⟨U,k⟩ := pick s (P:=fun i y => F i = y) d (fun i => ⟨_,rfl⟩)
  exact ⟨U,fun i => by obtain ⟨v,l,rfl⟩ := k i; exact l⟩

theorem test {Q : Obj A → Prop} (c : Indexed F) (a : Wide Q) :
    Defined B (one N R O) (fun i => Q (F i)) := by
  have k : Defined B (one N R O) (fun i => ∃ x, F i = x ∧ Q x) := by
    refine exObj s ?_
    intro Y Δ π m x h
    exact (graph s c (m.num (show Term (one N R O).num id from .inl rfl)) h).and (a h)
  exact k.congr fun i => ⟨fun ⟨_,e,t⟩ => e.symm ▸ t,fun t => ⟨_,rfl,t⟩⟩

theorem along {Q : Obj A → Prop} (c : Indexed F) (d : Wide Q)
    (b : Q (F A.raw.zero)) (p : ∀ i, Q (F i) → Q (F (A.raw.S i))) :
    ∀ i, Q (F i) :=
  numInd s A (test s (Q:=Q) c d) b p

theorem indexed_pair (f : Indexed F) (g : Indexed G) :
    Indexed (fun i => pair (F i) (G i)) := by
  apply of_graph s
  intro X Γ i z a b
  have q : Defined B Γ (fun t => ∃ x y, F (i t) = x ∧ G (i t) = y ∧ pair x y = z t) := by
    refine exObj s ?_
    intro Y Δ π m x r
    refine exObj s ?_
    intro Z Θ ρ k y v
    let d := (m.trans k).num a
    let u := r.comp (k.ground B)
    exact (graph s f d u).and ((graph s g d v).and
      (Defined.arithmetic s ((u.pair v).eq (b.comp ((m.trans k).ground B)))))
  exact q.congr fun i =>
    ⟨fun ⟨_,_,e,l,h⟩ => (congrArg₂ pair e l).trans h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem test_both (f : Indexed F) (g : Indexed G) (d : WRel J) :
    Defined B (one N R O) (fun i => J (F i) (G i)) := by
  have q : Defined B (one N R O) (fun i => ∃ x y, F i = x ∧ G i = y ∧ J x y) := by
    refine exObj s ?_
    intro Y Δ π m x r
    refine exObj s ?_
    intro Z Θ ρ k y v
    let a := (m.trans k).num (show Term (one N R O).num id from .inl rfl)
    let u := r.comp (k.ground B)
    exact (graph s f a u).and ((graph s g a v).and (d u v))
  exact q.congr fun i =>
    ⟨fun ⟨_,_,e,l,h⟩ => by rw [e,l]; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

#print axioms along
end Countable
end Inner

end OneY.WeakTR.Source
