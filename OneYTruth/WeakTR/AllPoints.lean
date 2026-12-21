import OneYTruth.WeakTR.PointSequence

/-! Include every node in every diagram of a sequence of names, keeping the set of nodes transitive. -/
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

def visits (A : Numbers B) (Z : R) (j : N) (x : Obj A) :=
  ∃ i T, Pack A Z i T ∧ ∃ h : Induct B.sets (SetTree.Edge A (asReal B T)),
    node ⟨asReal B T,h⟩ j = x

theorem visits_def (a : Term Γ.real u) (c : Term Γ.num n) (b : Shown B Γ p) :
    Defined B Γ (fun x => visits A (u x) (n x) (p x)) := by
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exR ?_
  intro Z Θ ρ m' r l
  refine (pack_def s A ((m.trans m').real a) (m'.num h) l).and ?_
  let T (z : Z) := Induct B.sets (SetTree.Edge A (asReal B (r z)))
  let q (z : {z // T z}) : SetTree.Point A :=
    ⟨⟨asReal B (r z.val),z.property⟩,n (π (ρ z.val))⟩
  have v : SetTree.Visible (ground B (Θ.sub T)) q :=
    ⟨visible B (l.sub T),((m.trans m').num c).sub T⟩
  exact guard (Defined.arithmetic s (SetTree.Def.induct A (visible B l)))
    (Defined.arithmetic s (v.expr.eq (b.comp (((m.trans m').trans (Map.sub Θ T)).ground B))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem visits.unique {j : N} (e : B.read U = B.read V)
    (p : visits A U j x) (q : visits A V j y) : x = y := by
  obtain ⟨i,T,u,h,rfl⟩ := p
  obtain ⟨k,S,v,g,rfl⟩ := q
  have a : asReal B T = asReal B S := Subtype.ext (single e u v).2
  have b : (⟨asReal B T,h⟩ : SetTree.Diagram A) = ⟨asReal B S,g⟩ := by
    generalize asReal B T = t at *
    generalize asReal B S = s at *
    subst t
    rfl
  exact congrArg (fun d => node d j) b

def diagrams (A : Numbers B) (U : R) : Catalogue A where
  read k x := ∃ i j, A.raw.pair i j = k ∧ ∃ V, slice B U i V ∧ visits A V j x
  test := by
    intro X Γ k x a b
    refine Defined.exN ?_
    intro Y Δ π m i c
    refine Defined.exN ?_
    intro Z Θ ρ n j d
    refine (Defined.arithmetic s (SetTree.Def.pair A (n.num c) d ((m.trans n).num a))).and
      (Defined.exR ?_)
    intro T Ξ σ o V g
    exact (slice_def (Term.const _) ((n.trans o).num c) g).and
      (visits_def s g (o.num d) (b.comp (((m.trans n).trans o).ground B)))
  single := by
    rintro _ x y ⟨i,j,rfl,V,h,k⟩ ⟨a,b,e,W,l,r⟩
    obtain ⟨rfl,rfl⟩ := SetTree.pair_inj A e
    exact visits.unique (slice.unique h l) k r
  down := by
    rintro _ x y ⟨i,j,rfl,V,h,k,T,g,d,rfl⟩ l
    obtain ⟨a,_,rfl⟩ := SetTree.mem_node.mp l
    exact ⟨_,i,a,rfl,V,h,k,T,g,d,rfl⟩

theorem gather (A : Numbers B) (U : R) :
    ∃ t, ∀ x, mem x t ↔ ∃ i, names A U i x := by
  obtain ⟨t,d⟩ := Catalogue.collect s (diagrams s A U)
  have p : Wide (fun x => ∃ i, names A U i x) := by
    intro X Γ x a
    refine Defined.exN ?_
    intro Y Δ π m i c
    exact names_def s (Term.const _) c (a.comp (m.ground B))
  obtain ⟨u,l⟩ := Wide.separate s (P:=fun x => ∃ i, names A U i x) p t
  refine ⟨u,fun x => (l _).trans ⟨And.right,fun h => ⟨(d _).mpr ?_,h⟩⟩⟩
  obtain ⟨i,V,h,j,T,p,q,r⟩ := h
  exact ⟨_,i,j,rfl,V,h,j,T,p,q,r⟩

#print axioms gather
end Countable
end Inner

end OneY.WeakTR.Source
