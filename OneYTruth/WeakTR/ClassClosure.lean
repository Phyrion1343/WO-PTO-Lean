import OneYTruth.WeakTR.Inlined

/-! Closure of the definable-class expansion under separation, comprehension, and recursion. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

variable {E : Cl N R}

theorem Expr.before {i j : X → N} (l : R) (u : Term U.num i) (v : Term U.num j) :
    Expr B U (fun x => Source.before B l (i x) (j x)) := by
  apply Expr.exN
  intro Y T π f k a
  exact (Expr.test _ a (f.1.num u)).and
    ((Expr.test _ a (f.1.num v)).and (Expr.bit a (Term.const l)))

theorem Op.cut (I : Index B) (i : N) : Op B (fun E => Flat.cut I E i) := by
  intro X U E u Y T π f j r a b
  exact (Expr.bit a (Term.const I.dom)).and
    ((Expr.before I.rel a (Term.const i)).and (u _ f j r a b))

theorem Closed.restrict (h : Closed B E) (I : Index B) (i : N) : Closed B (cut I E i) := by
  obtain ⟨F,u,p,d,rfl⟩ := h
  exact ⟨F,u,(fun Z => cut I (p Z) i),Op.comp (p:=fun Z => cut I Z i) (q:=p) (Op.cut I i) d,rfl⟩

variable (s : Basis B)
include s

theorem class_comp (v : Val N R (Subtype (Closed B))) (i X : ℕ) {φ : Form} (l : Low φ) :
    Closed B (fun k Y => (small B).holds
      ⟨update v.num i k,update v.real X Y,v.ord⟩ φ) := by
  obtain ⟨E,a,w,b,h⟩ := parameters s φ.slots v.ord
  refine ⟨E,a,_,body_op s l v.num v.real w b i X,?_⟩
  funext k Y
  apply Eq.symm
  apply propext
  unfold body
  refine eval (B:=B) (M:=small B) l rfl rfl rfl _ _ ?_ ?_ ?_
  · rfl
  · rfl
  exact fun j m => (h j (φ.free_slot m)).symm

theorem real_comp (v : Val N R (Subtype (Closed B))) (i : ℕ) {φ : Form} (l : Low φ) :
    B.sets (fun k => (small B).holds {v with num := update v.num i k} φ) := by
  have t := class_comp s v i 0 l
  let U := CtxOf N R N {id} ∅ (Seal B)
  have u : Term U.num id := .inl rfl
  refine s.separate _ ((t.visible _ (Sub.self U) _ _ u (Term.const (v.real 0))).congr ?_)
  intro x
  simp only [id_eq,update_eq_self]

theorem tr (v : Val N R (Subtype (Closed B))) {φ : Form} (l : Low φ)
    (fresh : ¬φ.free .ord 1) : (small B).holds v (recursion φ) := by
  apply (read_recursion _ _ _).mpr
  intro d
  let I : Index B := ⟨v.real 1,v.real 2,d⟩
  obtain ⟨E,a,w,b,h⟩ := parameters s φ.slots v.ord
  obtain ⟨G,F,g,_,y,z⟩ := append s a I (q:=step B φ v.num v.real w)
    (step_op s l _ _ w b)
  have t : Closed B F := ⟨G,g,y⟩
  refine ⟨⟨F,t⟩,fun i => ⟨⟨cut I F i,t.restrict I i⟩,fun _ _ => Iff.rfl,fun X => ?_⟩⟩
  refine (z i X).trans (and_congr Iff.rfl ?_)
  apply Iff.symm
  unfold step
  refine eval (B:=B) (M:=small B) l rfl rfl rfl _ _ ?_ ?_ ?_
  · rfl
  · rfl
  intro j m
  have e : j ≠ 1 := by rintro rfl; exact fresh m
  by_cases f : j = 0
  · subst j
    simp only [update_self]
    rfl
  simp only [update_of_ne f,update_of_ne e]
  exact (h j (φ.free_slot m)).symm

#print axioms real_comp
#print axioms tr
end Flat

end OneY.WeakTR.Source
