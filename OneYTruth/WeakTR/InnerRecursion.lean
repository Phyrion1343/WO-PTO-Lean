import OneYTruth.WeakTR.HistoryLocal

/-! The inner class domain witnesses the exact recursion schema, with the designated output slot fresh. -/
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


variable {Z : O}

theorem result (o : Order D R₀ G) (h : Low φ)
    (z : Solution B D.val R₀.val (program v φ) Z) : Am (graph A Z) := by
  have d : WRel (graph A Z) := by
    intro X Γ i x a b
    exact graph_def s (Term.const Z) a b
  refine ⟨d,?_⟩
  refine (((reflect_low s (varies s D G v d) h).later.and s (short_often s v φ.width)).and s
    (class_params s (E:=slots v) (fun k => (v.ord k).property) φ.width)).imp ?_
  rintro t l m ⟨⟨r,a⟩,F,d₁,b⟩
  refine localize s o l d (step_def s v o h l d₁)
    (fits l m h (computes s o h z) r a b) ?_
  rintro _ _ ⟨n,y,rfl,rfl,k⟩
  obtain ⟨H,_,f⟩ := z n
  exact (bits _ _ _).mpr (((f _).mp k).1)

theorem recurs (v : LocalEnv A) (h : Low φ) (fresh : ¬φ.free .ord 1) :
    (universeOf A).holds v (recursion φ) := by
  rw [read_recursion]
  intro wo
  let D := v.real 1
  let R₀ := v.real 2
  obtain ⟨G,l,u⟩ := graph_before s R₀
  have o : Order D R₀ G := ⟨(absolute s D R₀).mp wo,l,u⟩
  obtain ⟨Z,z⟩ := run s v h o
  have q := result s o h z
  let E : Code A := ⟨_,q⟩
  refine ⟨E,fun n => ?_⟩
  let H : Code A := ⟨_,past_class s o q n⟩
  refine ⟨H,?_,?_⟩
  · intro j x
    change cut D G (graph A Z) (num A n) (num A j) (unbox A x) ↔
      B.mem j D.val ∧ before B R₀.val j n ∧ graph A Z (num A j) (unbox A x)
    rw [cut,unbox,bits,o.spec]
  intro x
  change graph A Z (num A n) (obj A x.val) ↔ B.mem n D.val ∧ _
  rw [computes s o h z _ _ (full _ _) x.property (subset _ _),unbox,bits]
  refine and_congr Iff.rfl ?_
  rw [update_comm (by decide : (1 : ℕ) ≠ 0)]
  let w : LocalEnv A := ⟨update v.num 0 n,update v.real 0 x,update v.ord 0 H⟩
  refine Iff.trans ?_ (Aux.F.fresh_ord (universeOf A) w E fresh).symm
  refine Iff.trans ?_ (decoded s Subtype.val h w)
  simp only [w,comp_update]
  change eval L (feed D G (slots v) (graph A Z) (num A n)) (update (digits v) 0 (num A n))
    (update (short v φ.width) 0 (unbox A x)) φ ↔
    eval L (feed D G (slots v) (graph A Z) (num A n)) (update (digits v) 0 (num A n))
    (update (reals v) 0 (unbox A x)) φ
  refine vars h (fun _ _ => rfl) ?_
  intro k l
  by_cases e : k = 0
  · simp [e]
  rw [update_of_ne e,update_of_ne e]
  exact if_pos (Aux.F.below_width l)

#print axioms recurs
end Stages

end Inner

end OneY.WeakTR.Source
