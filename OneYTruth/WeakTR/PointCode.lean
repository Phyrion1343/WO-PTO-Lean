import OneYTruth.WeakTR.Dependent
import OneYTruth.WeakTR.Catalogue

/-! Real names for arbitrary pointed graphs. Reserve one tag for the root and one for the edge real. All name tests allow previous class parameters. -/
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

def Pack (A : Numbers B) (Z : R) (i : N) (T : R) :=
  (∀ j, before B Z A.raw.zero j ↔ j = i) ∧
  (∀ j, before B Z (A.raw.S A.raw.zero) j ↔ B.mem j T)

def Presents (A : Numbers B) (Z : R) (x : Obj A) :=
  ∃ i T, Pack A Z i T ∧ ∃ h : Induct B.sets (SetTree.Edge A (asReal B T)),
    node ⟨asReal B T,h⟩ i = x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem single {i₀ j₀ : N} (e : B.read U = B.read V) (u : Pack A U i₀ W)
    {T : R} (v : Pack A V j₀ T) : i₀ = j₀ ∧ B.read W = B.read T := by
  have b (i j) : before B U i j ↔ before B V i j := by
    rw [before_iff A,before_iff A]
    exact Iff.of_eq (congrFun e _)
  exact ⟨(v.1 _).mp ((b _ _).mp ((u.1 _).mpr rfl)),funext fun j =>
    propext ((u.2 j).symm.trans ((b _ _).trans (v.2 _)))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem same (e : B.read U = B.read V) (p : Presents A U x) (q : Presents A V y) : x = y := by
  obtain ⟨i,T,u,h,rfl⟩ := p
  obtain ⟨j,S,v,g,rfl⟩ := q
  obtain ⟨rfl,l⟩ := single e u v
  have a : asReal B T = asReal B S := Subtype.ext l
  have b : (⟨asReal B T,h⟩ : SetTree.Diagram A) = ⟨asReal B S,g⟩ := by
    generalize asReal B T = t at *
    generalize asReal B S = s at *
    subst t
    rfl
  exact congrArg (fun d => node d i) b

theorem give (x : Obj A) : ∃ Z, Presents A Z x := by
  obtain ⟨⟨⟨q,h⟩,i⟩,rfl⟩ := SetTree.points x
  obtain ⟨T,rfl⟩ := asReal_surj B q
  let P (a b : N) := (a = A.raw.zero ∧ b = i) ∨
    (a = A.raw.S A.raw.zero ∧ B.mem b T)
  have k : Binary B P := by
    intro X Γ a b u v
    exact ((Defined.eqN s u (Term.const _)).and (Defined.eqN s v (Term.const _))).or
      ((Defined.eqN s u (Term.const _)).and (Defined.mem v (Term.const _)))
  obtain ⟨Z,l⟩ := encode s A k
  refine ⟨Z,i,T,⟨?_,?_⟩,h,rfl⟩ <;> intro j <;>
    simp [l,P,A.succ_ne _,Ne.symm (A.succ_ne _)]

theorem pack_def (A : Numbers B) (a : Term Γ.real u) (b : Term Γ.num n) (d : Term Γ.real v) :
    Defined B Γ (fun x => Pack A (u x) (n x) (v x)) := by
  refine Defined.and (Defined.allN ?_) (Defined.allN ?_)
  · intro Y Δ π m j l
    exact (Defined.before_def (m.real a) (Term.const _) l).iff (Defined.eqN s l (m.num b))
  intro Y Δ π m j l
  exact (Defined.before_def (m.real a) (Term.const _) l).iff (Defined.mem l (m.real d))

theorem presents_def (a : Term Γ.real u) (b : Shown B Γ p) :
    Defined B Γ (fun x => Presents A (u x) (p x)) := by
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exR ?_
  intro Z Θ ρ n r l
  refine (pack_def s A ((m.trans n).real a) (n.num h) l).and ?_
  let T (z : Z) := Induct B.sets (SetTree.Edge A (asReal B (r z)))
  let q (z : {z // T z}) : SetTree.Point A :=
    ⟨⟨asReal B (r z.val),z.property⟩,i (ρ z.val)⟩
  have v : SetTree.Visible (ground B (Θ.sub T)) q :=
    ⟨visible B (l.sub T),(n.num h).sub T⟩
  exact guard (Defined.arithmetic s (SetTree.Def.induct A (visible B l)))
    (Defined.arithmetic s (v.expr.eq (b.comp (((m.trans n).trans (Map.sub Θ T)).ground B))))

#print axioms presents_def
end Countable
end Inner

end OneY.WeakTR.Source
