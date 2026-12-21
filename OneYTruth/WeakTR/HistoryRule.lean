import OneYTruth.WeakTR.AddRow

/-! External solution of the recursion for the full constructible real domain. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Stages
variable {D R₀ : Real A} {G : Obj A}


def graph (A : Numbers B) (Z : O) (i x : Obj A) :=
  ∃ n r, num A n = i ∧ obj A r = x ∧ atStage B Z n r

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem graph_iff (Z : O) (A : Numbers B) (n : N) (r : R) :
    graph A Z (num A n) (obj A r) ↔ atStage B Z n r := by
  refine ⟨?_,fun h => ⟨n,r,rfl,rfl,h⟩⟩
  rintro ⟨k,q,e,a,b⟩
  obtain rfl := SetTree.injective A e
  exact (s.real_congr _ _ ((obj_ext _).mp a)).mp b

theorem graph_def {Z : X → O} (z : Term Γ.ord Z) (u : Shown B Γ p) (v : Shown B Γ q) :
    Defined B Γ (fun x => graph A (Z x) (p x) (q x)) := by
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exR ?_
  intro T Θ ρ n r k
  exact (Defined.arithmetic s ((Expr.num A (n.num h)).eq (u.comp ((m.trans n).ground B)))).and
    ((Defined.arithmetic s ((obj_expr A k).eq (v.comp ((m.trans n).ground B)))).and
      (Defined.atClass ((m.trans n).ord z) (n.num h) k))

def program (v : LocalEnv A) (φ : Form) (n : N) (r : R) (H : O) :=
  eval L (update (slots v) 0 (graph A H)) (update (digits v) 0 (num A n))
    (update (short v φ.width) 0 (obj A r)) φ

theorem run (v : LocalEnv A) (h : Low φ) (o : Order D R₀ G) :
    ∃ Z, Solution B D.val R₀.val (program v φ) Z := by
  refine Defined.solve (p:=program v φ) ?_ s o.wo
  refine ambient s h (e:=fun x : N × R × O => update (slots v) 0 (graph A x.2.2))
    (u:=fun x => update (digits v) 0 (num A x.1))
    (v:=fun x => update (short v φ.width) 0 (obj A x.2.1)) ?_ ?_ ?_
  · intro k Y Δ π m i r a b
    by_cases l : k = 0
    · simp only [l,update_self]
      exact graph_def s (m.ord (a:=fun x => x.2.2) (.inl rfl)) a b
    simp only [update_of_ne l]
    exact (v.ord k).property.wide a b
  · intro k
    by_cases l : k = 0
    · simp only [l,update_self]
      exact Expr.num A (.inl rfl)
    simp only [update_of_ne l]
    exact Expr.const _ _
  intro k
  by_cases l : k = 0
  · simp only [l,update_self]
    exact obj_expr A (.inl rfl)
  simp only [update_of_ne l]
  exact Expr.const _ _

def cut (D : Real A) (G : Obj A) (J : Obj A → Obj A → Prop) (i j x : Obj A) :=
  mem j (unbox A D) ∧ Entry G j i ∧ J j x

def feed (D : Real A) (G : Obj A) (E : Pred A) (J : Obj A → Obj A → Prop)
    (i : Obj A) := update E 0 (cut D G J i)

omit [Nonempty N] [Nonempty R] in
theorem varies (D : Real A) (G : Obj A) (v : LocalEnv A) (d : WRel J) :
    Varies (feed D G (slots v) J) := by
  intro k X Γ i j x a b h
  by_cases l : k = 0
  · simp only [feed,l,update_self]
    exact (Defined.arithmetic s (b.mem (.const _ _))).and
      ((Defined.arithmetic s ((Expr.const _ G).entry b a)).and (d b h))
  simp only [feed,update_of_ne l]
  exact (v.ord k).property.wide b h

omit [Nonempty N] [Nonempty R] in
theorem past_class (o : Order D R₀ G) (a : Am J) (n : N) :
    Am (cut D G J (num A n)) := by
  constructor
  · intro X Γ i x b h
    exact (Defined.arithmetic s (b.mem (.const _ _))).and
      ((Defined.arithmetic s ((Expr.const _ G).entry b (.const _ _))).and (a.wide b h))
  refine a.local_def.imp ?_
  rintro t _ _ ⟨K,l,d⟩
  refine ⟨cut D G K (num A n),?_,?_⟩
  · intro X Γ i x b h
    exact (Relative.Def.mem b (.const D.property)).and
      ((Relative.Def.entry (.const o.inside) b (.const (num_L _ _))).and (l b h))
  exact fun i x u h k => and_congr Iff.rfl (and_congr Iff.rfl (d _ _ u h k))

#print axioms run
end Stages

end Inner

end OneY.WeakTR.Source
