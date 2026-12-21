import OneYTruth.WeakTR.InnerWO

/-! Ambient formulas on pointed graphs may also mention the existing third-sort parameters. Each quantified object has a real and a root, with an internal induction test. -/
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

theorem guard {Q : {x // P x} → Prop} (d : Defined B Γ P)
    (q : Defined B (Γ.sub P) Q) : Defined B Γ (fun x => ∃ h : P x, Q ⟨x,h⟩) := by
  obtain ⟨p,n,a,b,low,l,u,v,t⟩ := q
  choose m f e using fun i => SetTree.Term.unsub (s:=Γ.num) (P:=P) (l i)
  choose r j g using fun i => SetTree.Term.unsub (s:=Γ.real) (P:=P) (u i)
  choose s z w using fun i => SetTree.Term.unsub (s:=Γ.ord) (P:=P) (v i)
  have a₀ : Defined B Γ (fun x => B.holds (env m r s x) p) := ⟨p,m,r,s,low,f,j,z,fun _ => Iff.rfl⟩
  refine (d.and a₀).congr fun x => ?_
  have eq (h : P x) : B.holds (env m r s x) p ↔ Q ⟨x,h⟩ :=
    (Match.holds _ _ ⟨fun i _ => (e i ⟨x,h⟩).symm,fun i _ => (g i ⟨x,h⟩).symm,
      fun i _ => (w i ⟨x,h⟩).symm⟩).trans (t ⟨x,h⟩)
  exact ⟨fun ⟨h,z⟩ => ⟨h,(eq _).mp z⟩,fun ⟨h,z⟩ => ⟨h,(eq _).mpr z⟩⟩


abbrev Shown (B : Structure N R O) {A : Numbers B} (Γ : Ctx N R O X) (f : X → Obj A) :=
  Expr (ground B Γ) f

theorem exObj [Nonempty N] [Nonempty R] [Nonempty O] {c} (s : Source.Model c B)
    {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Obj A, Shown B Δ p → Defined B Δ (fun y => P (π y) (p y))) :
    Defined B Γ (fun x => ∃ z, P x z) := by
  have f : Defined B Γ (fun x => ∃ r : R, ∃ i : N,
      ∃ h : Induct B.sets (SetTree.Edge A (asReal B r)),
        P x (node ⟨asReal B r,h⟩ i)) := by
    apply Defined.exR
    intro Y Δ π m r l
    apply Defined.exN
    intro Z Θ ρ n i k
    let T (z : Z) := Induct B.sets (SetTree.Edge A (asReal B (r (ρ z))))
    let q (z : {z // T z}) : SetTree.Point A :=
      ⟨⟨asReal B (r (ρ z.val)),z.property⟩,i z.val⟩
    have v : SetTree.Visible (ground B (Θ.sub T)) q :=
      ⟨visible B ((n.real l).sub T),k.sub T⟩
    exact guard (Defined.arithmetic s (SetTree.Def.induct A (visible B (n.real l))))
      (d _ ((m.trans n).trans (Map.sub Θ T)) _ v.expr)
  refine f.congr fun x => ⟨fun ⟨_,_,_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨z,p⟩
  obtain ⟨⟨⟨r,h⟩,i⟩,rfl⟩ := SetTree.points z
  obtain ⟨u,rfl⟩ := asReal_surj B r
  exact ⟨u,i,h,p⟩

theorem allObj [Nonempty N] [Nonempty R] [Nonempty O] {c} (s : Source.Model c B)
    {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Obj A, Shown B Δ p → Defined B Δ (fun y => P (π y) (p y))) :
    Defined B Γ (fun x => ∀ z, P x z) :=
  (exObj s (P:=fun x z => ¬P x z) (fun π m y t => (d π m y t).neg)).neg.congr fun _ => by simp

theorem obj_expr {u : X → R} (A : Numbers B) (a : Term Γ.real u) :
    Shown B Γ (fun x => obj A (u x)) := by
  apply Expr.by_members
  intro Y Δ π m z v
  have d : SetTree.Def A Δ (fun y => ∃ i, num A i = z y ∧ B.mem i (u (π y))) := by
    apply SetTree.exN
    intro Z Θ ρ n i h
    exact ((Expr.num A h).eq (v.comp n)).and (SetTree.Def.mem A h ((m.trans n).real (visible B a)))
  refine d.congr fun y => ⟨?_,?_⟩
  · rintro ⟨i,e,t⟩
    rw [← e]
    exact (bits _ _ _).mpr t
  intro h
  obtain ⟨i,e⟩ := (numbers _ _).mp (subset _ _ _ h)
  exact ⟨i,e,(bits _ _ _).mp (e.symm ▸ h)⟩

def Wide (P : Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {x : X → Obj A},
    Shown B Γ x → Defined B Γ (fun i => P (x i))

def WRel (p : Obj A → Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {x y : X → Obj A},
    Shown B Γ x → Shown B Γ y → Defined B Γ (fun i => p (x i) (y i))

#print axioms exObj
#print axioms obj_expr
end Inner

end OneY.WeakTR.Source
