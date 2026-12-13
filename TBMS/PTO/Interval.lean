import Mathlib.Tactic.FinCases
import TBMS.PTO.Levels
import OneYTruth.OmegaPTO.Unary
import OneYTruth.PairPTO.Full

/-! The complete-price 1-Y witness has transitive relations, directly
by the min-triangle invariant of its finite stages. -/
namespace TBMS.PTO
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section

theorem source_trans {r k : Nat} {i x y z : Source.Point r}
    (h : Source.rel k i x y) (g : Source.rel k i y z) : Source.rel k i x z := by
  obtain ⟨s,a⟩ := h
  obtain ⟨t,b⟩ := g
  obtain ⟨l,p,hxy,m⟩ := (Source.edge_iff (Nat.le_max_left s t)
    a.2.1 a.2.2.1.1 a.2.2.1.2.1).mpr a
  obtain ⟨_,_,hyz,n⟩ := (Source.edge_iff (Nat.le_max_right s t)
    b.2.1 b.2.2.1.1 b.2.2.1.2.1).mpr b
  let D := Source.stage r (max s t)
  have e := (D.valid.layer l).same hxy.2.2 hyz.2.2 (D.slot hyz.2.1)
  refine ⟨max s t,l,p,⟨hxy.1,hyz.2.1,hxy.2.2.trans hyz.2.2⟩,?_⟩
  exact le_trans ((le_min m n).trans_eq e) (min_le_left _ _)

namespace Interval
open OmegaY.PTO (append_strict)
variable {X : Type} [LinearOrder X] {L : Nat → Nat → Prop}
  {P : Pair 1 ((· < ·) : X → X → Prop)} {t x y : X}

abbrev Piece (t y : X) := {z : X // t < z ∧ z ≤ y}

theorem room (P : Pair 1 ((· < ·) : X → X → Prop)) (h : t < P.left) :
    ∃ x y z, t < x ∧ x < y ∧ y < z ∧ z < P.left ∧ P.rel 0 t x y := by
  have top := P.initial 0 (by decide)
  have more {a : X} (l : a < P.left) :
      ∃ b, a < b ∧ b < P.left ∧ P.rel 0 t b P.left :=
    P.supply (fun u v => u.trans v) lt_irrefl lt_trichotomy top h l
  obtain ⟨x,tx,xp,r⟩ := more h
  let f : Fin 3 → X := ![t,x,P.left]
  have fs : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact tx
    · exact xp
  have bd (i) : f i < P.right :=
    (fs.monotone (show i ≤ (2 : Fin 3) from Fin.le_last _)).trans_lt P.ordered
  obtain ⟨g,m,b,fix,keep,_⟩ := OmegaY.PTO.Unary.complete P f 2 fs bd top
  have a : g 0 = t := fix 0 (by decide)
  have d : g 1 = x := fix 1 (by decide)
  have xy : x < g 2 := d.symm.trans_lt (m (show (1 : Fin 3) < 2 by decide))
  obtain ⟨z,yz,zp,_⟩ := more (b 2)
  refine ⟨x,g 2,z,tx,xy,yz,zp,?_⟩
  rw [← a,← d]
  exact keep 0 0 1 2 r

end Interval
end
end TBMS.PTO

