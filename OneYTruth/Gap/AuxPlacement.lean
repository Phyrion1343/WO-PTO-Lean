import OneYTruth.Gap.AuxCopy

/-! Read all arithmetic tests of the head and deduce the exact placement. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Thin Reduct
open SetTree (Obj Expr)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : SetTree.Arithmetic B.test B.sets}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y}

namespace Copy
variable (G : Copy H B A)
variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)

include G h
theorem matrix {p : Formula} (m : Matrix false p)
    {σ : X → ℕ → Old V} (d : ∀ i, Object Γ (fun x => G.j (σ x i))) :
    Def B Γ (fun x => EdgeCode.Sat (part V) p (σ x)) := by
  induction m generalizing X with
  | eq i j => exact (arithmetic h ((d i).eq (d j))).congr fun _ => G.injective.eq_iff
  | mem i j => exact (arithmetic h ((d i).mem (d j))).congr fun _ => G.faithful _ _
  | neg _ ih => exact (ih d).neg
  | both _ _ ih jh => exact (ih d).and (jh d)
  | @exists' p i _ _ ih =>
    refine G.ex h (P:=fun x z => EdgeCode.Sat (part V) p (update (σ x) i z)) ?_
    intro Y Δ π b z t
    refine ih (σ:=fun y => update (σ (π y)) i (z y)) ?_
    intro j
    by_cases e : j = i
    · simp only [e,update_self]
      exact t
    simp only [update_of_ne e]
    exact (d j).comp (b.ground B)
  | @bd p i j ne _ ih =>
    simp only [EdgeCode.Sat,bounded,bel,Formula.Real,update_self,update_of_ne ne.symm]
    refine G.ex h (P:=fun x z => Mem (part V) z (σ x j) ∧
      EdgeCode.Sat (part V) p (update (σ x) i z)) ?_
    intro Y Δ π b z t
    refine ((arithmetic h (t.mem ((d j).comp (b.ground B)))).congr
      (Q:=fun y => Mem (part V) (z y) (σ (π y) j)) (fun _ => G.faithful _ _)).and
      (ih (σ:=fun y => update (σ (π y)) i (z y)) ?_)
    intro a
    by_cases e : a = i
    · simp only [e,update_self]
      exact t
    simp only [update_of_ne e]
    exact (d a).comp (b.ground B)

open Thin.BareRun

theorem tests (t : ℕ) :
    Compare.Binary B (fun x y => KitEval.tests (kit (canonical H)) t (G.e x) (G.e y)) := by
  intro X Γ u v a b
  let σ (x : X) (i : ℕ) := if i = 0 then NatPlus.wObj H else
      if i = 1 then OldInduction.old H (G.e (u x)) else OldInduction.old H (G.e (v x))
  have n {u : X → N} (l : Term Γ.num u) :
      Object Γ (fun x => G.j (OldInduction.old H (G.e (u x)))) := by
    simp only [G.num]
    exact (SetTree.node_def _ (SetTree.natGraph A) _ l).expr
  have d (i) : Object Γ (fun x => G.j (σ x i)) := by
    by_cases f : i = 0
    · simp only [σ,if_pos f]; exact Expr.const _ _
    by_cases k : i = 1
    · simp only [σ,if_neg f,if_pos k]; exact n a
    simp only [σ,if_neg f,if_neg k]; exact n b
  refine (G.matrix h ((formula t).small 0 1 2) d).congr fun x => ?_
  rw [EdgeCode.Sat,(formula t).read]
  exact correct (canonical H) _ _ _

noncomputable def other : Compare.Other B (KitEval.tests (kit (canonical H))) where
  raw := structureOf (canonical H)
  e := G.e
  lt x y := by
    rw [order]
    exact (G.faithful (OldInduction.old H (G.e x)) (OldInduction.old H (G.e y))).symm.trans
      (by rw [G.num,G.num,SetTree.lt_num])
  zero := by rw [order]; exact (discrete (canonical H)).zero
  succ := by rw [order]; exact (discrete (canonical H)).succ
  law := pairLaw (canonical H)
  tests := G.tests h

theorem agrees (t : ℕ) (x y : N) :
    Eliminate.relation H t (G.e x) (G.e y) ↔ B.test t x y :=
  (correct (canonical H) t _ _).trans ((G.other h).agreement A h _ x y)

noncomputable def placement : RankTransfer.Placement H B.test B.sets where
  B := SetTree.background A
  e := G.e
  agree := G.agrees h
  map := G.j
  mem := G.faithful
  nums := G.num
  pair _ _ _ p := G.pair p
  down := G.down
  source := SetTree.source A

#print axioms agrees
#print axioms placement
end Copy
end OmegaY.PTO.Gap.Aux
