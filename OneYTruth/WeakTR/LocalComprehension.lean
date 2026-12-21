import OneYTruth.WeakTR.Sections

/-! Closure of the inner-model classes under comprehension, including quantified real variables. -/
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

def formula (v : LocalEnv A) (i j : ℕ) (φ : Form) (u x : Obj A) :=
  eval L (slots v) (update (digits v) i u) (update (short v φ.width) j x) φ

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem varies_slots (v : LocalEnv A) : Varies (fun _ => slots v) := by
  intro k X Γ u i x _ p q
  exact (v.ord k).property.wide p q

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem represents (v : LocalEnv A) (i j : ℕ) (h : Low φ) (n : N) (r : Real A) :
    formula v i j φ (num A n) (unbox A r) ↔
      (universeOf A).holds {v with num := update v.num i n,real := update v.real j r} φ := by
  refine Iff.trans ?_ (decoded s Subtype.val h _)
  unfold formula digits
  simp only [comp_update]
  refine vars h (fun _ _ => rfl) ?_
  intro k l
  by_cases e : k = j
  · simp [e]
  rw [update_of_ne e,update_of_ne e]
  exact if_pos (Aux.F.below_width l)

theorem comprehension (v : LocalEnv A) (i j : ℕ) (h : Low φ) : Am (formula v i j φ) := by
  constructor
  · intro X Γ u z a b
    refine ambient s h (e:=fun _ => slots v)
      (u:=fun x => update (digits v) i (u x))
      (v:=fun x => update (short v φ.width) j (z x)) ?_ ?_ ?_
    · intro k Y Δ π m _ _ p q
      exact (v.ord k).property.wide p q
    · intro k
      by_cases w : k = i
      · simp only [w,update_self]; exact a
      simp only [update_of_ne w]; exact Expr.const _ _
    intro k
    by_cases w : k = j
    · simp only [w,update_self]; exact b
    simp only [update_of_ne w]; exact Expr.const _ _
  refine (((reflect_low s (varies_slots v) h).later.and s (short_often s v φ.width)).and s
    (class_params s (E:=slots v) (fun k => (v.ord k).property) φ.width)).imp ?_
  rintro t l m ⟨⟨r,a⟩,F,d,b⟩
  let K (u x : Obj A) :=
    eval (members t) F (update (digits v) i u) (update (short v φ.width) j x) φ
  refine ⟨K,?_,?_⟩
  · intro X Γ u z p q
    refine bounded_eval s h (e:=fun _ => F)
      (u:=fun x => update (digits v) i (u x))
      (v:=fun x => update (short v φ.width) j (z x)) ?_ ?_ ?_ l
    · intro k Y Δ π m _ _ f g
      exact d k f g
    · intro k
      by_cases w : k = i
      · simp only [w,update_self]; exact p
      simp only [update_of_ne w]; exact Relative.Term.const (num_L _ _)
    intro k
    by_cases w : k = j
    · simp only [w,update_self]; exact q
    simp only [update_of_ne w]; exact Relative.Term.const ((short_in _ _ _).1)
  intro u z hu hz cz
  have n := update_in (M:=fun k => mem k (omega A)) (σ:=digits v) (fun _ => full _ _) i hu
  have y := a.update j hz cz
  exact (r u (seed_num m hu) _ _ (fun k => seed_num m (n k)) y.inside).trans
    (calls h (fun k w => b k (Aux.F.below_width w)) n y)

theorem class_comp (v : LocalEnv A) (i j k : ℕ) (h : Low φ) (w : ¬φ.free .ord k) :
    (universeOf A).holds v (collect i j k φ) := by
  rw [read_collect]
  let Z : Code A := ⟨_,comprehension s v i j h⟩
  exact ⟨Z, fun n r => (represents s v i j h n r).trans
    (F.fresh_ord (universeOf A) ⟨update v.num i n,update v.real j r,v.ord⟩ Z w).symm⟩

theorem bit_comp (v : LocalEnv A) (i j : ℕ) (h : Low φ) (w : ¬φ.free .set j) :
    (universeOf A).holds v (Aux.F.compre i j φ) := by
  let r := v.real j
  obtain ⟨u,f⟩ := has_name (section_real s (comprehension s v i j h) r.property (subset _ _))
  rw [Aux.F.compre,Aux.F.ex_set]
  refine ⟨u,?_⟩
  intro n
  rw [Aux.F.holds_iff,Frame.holds,Frame.atom]
  simp only [update_self]
  refine (Iff.of_eq (congrFun f n)).trans ((represents s v i j h n r).trans ?_)
  change (universeOf A).holds {v with num := update v.num i n, real := update v.real j (v.real j)} φ ↔ _
  rw [update_eq_self]
  exact (Aux.F.fresh_set (universeOf A) {v with num := update v.num i n} u w).symm

#print axioms class_comp
#print axioms bit_comp
end Inner

end OneY.WeakTR.Source
