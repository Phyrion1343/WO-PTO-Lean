import OneYTruth.Gap.AuxOrdinal
import OneYTruth.WeakTR.Normal

/-! Full second-order comprehension, class comprehension, and recursion in nonstandard models. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux


namespace Low
variable {p q : Form}
theorem neg (a : Low p) : Low p.neg := .imp a .bot
theorem both (a : Low p) (b : Low q) : Low (p.both q) := (a.imp b.neg).neg
theorem iff (a : Low p) (b : Low q) : Low (p.iff q) := (a.imp b).both (b.imp a)
theorem exN (a : Low p) (i : ℕ) : Low (F.ex .num i p) := (Low.num i a.neg).neg
theorem exR (a : Low p) (i : ℕ) : Low (F.ex .set i p) := (Low.real i a.neg).neg

theorem numbers (p : Formula) : Low (F.numbers p) := by
  induction p with
  | eq i j => exact .equ i j
  | rel t i j => exact .tst t i j
  | mem i X => exact .bit i X
  | neg _ a => exact a.neg
  | and _ _ a b => exact a.both b
  | ex i _ a => exact a.exN i
  | exSet X _ a => exact a.exR X

end Low
namespace Model
variable {N R C : Type} {c : Bool} {B : Structure N R C} (s : Model c B)
include s

theorem comp (v : Val N R C) (i : ℕ) {p : Form} (h : Low p) :
    B.sets (fun n => B.holds {v with num := update v.num i n} p) := by
  obtain ⟨X,_,f⟩ := p.fresh .set 0
  have e := s.sat _ (Ax.sets i X h f) v
  rw [F.compre,F.ex_set] at e
  obtain ⟨a,q⟩ := e
  refine ⟨a,funext fun n => propext ?_⟩
  have l := (F.holds_iff _ _ _ _).mp (q n)
  have u := F.fresh_set B {v with num := update v.num i n} a f
  simpa only [Frame.holds,Frame.atom,update_self,Frame.read] using l.trans u

theorem classes (v : Val N R C) (i X : ℕ) {p : Form} (h : Low p) :
    ∃ E, ∀ n Y, atStage B E n Y ↔
      B.holds {v with num := update v.num i n, real := update v.real X Y} p := by
  obtain ⟨Z,_,f⟩ := p.fresh .ord 0
  obtain ⟨E,a⟩ := (read_collect B v i X Z p).mp (s.sat _ (Ax.classes i X Z h f) v)
  exact ⟨E,fun n Y => (a n Y).trans
    (F.fresh_ord B ⟨update v.num i n,update v.real X Y,v.ord⟩ E f)⟩

theorem tr (v : Val N R C) {p : Form} (h : Low p) (f : ¬p.free .ord 1)
    (w : InternalWO B (v.real 1) (v.real 2)) :
    ∃ E, ∀ i, ∃ H, Earlier B (v.real 1) (v.real 2) E i H ∧
      ∀ X, atStage B E i X ↔ B.mem i (v.real 1) ∧
        B.holds ⟨update v.num 0 i, update v.real 0 X, update v.ord 0 H⟩ p := by
  obtain ⟨E,e⟩ := (read_recursion B v p).mp (s.sat _ (Ax.recurs h f) v) w
  refine ⟨E,fun i => ?_⟩
  obtain ⟨H,a,b⟩ := e i
  refine ⟨H,a,fun X => (b X).trans (and_congr_right fun _ => ?_)⟩
  rw [update_comm (by decide : (1 : ℕ) ≠ 0)]
  exact F.fresh_ord B ⟨update v.num 0 i,update v.real 0 X,update v.ord 0 H⟩ E f

variable [Nonempty C]
theorem setInd : Valid B.test B.sets (inductionOn lessIndex) :=
  (B.valid_numbers s.eq _).mp (s.sat _ Ax.natInd)

theorem full : OmegaY.PTO.Gap.SetTree.Full B.test B.sets := by
  intro p x X f σ η a
  choose r hr using a
  have e : B.read ∘ r = η := funext hr
  let v : Val N R C := ⟨σ,r,fun _ => Classical.arbitrary C⟩
  have m := s.comp v x (Low.numbers p)
  refine ⟨_,m,Formula.real_all _ _ |>.mpr fun n => ?_⟩
  have u := B.numbers s.eq p {v with num := update σ x n}
  change B.holds {v with num := update σ x n} _ ↔
    p.Real B.test B.sets (update σ x n) (B.read ∘ r) at u
  rw [e] at u
  simp only [Formula.Real,Formula.real_imp,update_self,Formula.real_updateSet f]
  exact ⟨u.mp,u.mpr⟩

theorem base [Nonempty R] : ModelOf paBase B.test B.sets := by
  refine ⟨⟨_,B.admits (Classical.arbitrary R)⟩,?_⟩
  intro p t
  cases t with
  | number a => exact (B.valid_numbers s.eq _).mp (s.sat _ (Ax.arithmetic a))
  | induction => exact s.setInd
  | comp _ f => exact s.full _ _ _ f

theorem arithmetic [Nonempty R] [Nonempty N] :
    Nonempty (OmegaY.PTO.Gap.SetTree.Arithmetic B.test B.sets) :=
  OmegaY.PTO.Gap.SetTree.arithmetic s.base s.full

end Model
#print axioms Model.tr
#print axioms Model.arithmetic

end OneY.WeakTR.Source
