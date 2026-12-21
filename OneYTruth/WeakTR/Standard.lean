import OneYTruth.WeakTR.Certificates

/-! Standardness in the generated 1-Y order, with an explicit path from [1,4]. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

theorem path0 : ExpansionPath w0 w1 := by
  have h := ExpansionPath.single w0 2
  apply h.trans
  have e := values0
  exact lower (x:=2) (n:=9) (y:=5) e rfl rfl (by decide) (by decide)

theorem path1 : ExpansionPath w1 w2 := by
  have h := ExpansionPath.single w1 1
  apply h.trans
  have e := values1
  exact lower (x:=3) (n:=7) (y:=3) e rfl rfl (by decide) (by decide)

theorem path2 : ExpansionPath w2 w3 := by
  have h := ExpansionPath.single w2 1
  apply h.trans
  have e := values2
  rw [ZeroY.Expr.ext (t:=w3) e]
  exact .refl _

theorem path3 : ExpansionPath w3 w4 := by
  have h := ExpansionPath.single w3 2
  apply h.trans
  have e := values3
  rw [ZeroY.Expr.ext (t:=w4) e]
  exact .refl _

theorem path4 : ExpansionPath w4 w5 := by
  have h := ExpansionPath.single w4 1
  have l := h.trans (path_take _ 8)
  apply l.trans
  have e : ((expand w4 1).take 8).values = [1,3,4,2,5,8,10,15] := by
    change (expand w4 1).values.take 8 = _
    rw [values4]
    rfl
  exact lower (x:=7) (n:=15) (y:=5) e rfl rfl (by decide) (by decide)

theorem path5 : ExpansionPath w5 w6 := by
  have h := ExpansionPath.single w5 1
  apply h.trans
  have e := values5
  rw [ZeroY.Expr.ext (t:=w6) e]
  exact .refl _

theorem path6 : ExpansionPath w6 theta := by
  have h := ExpansionPath.single w6 1
  have l := h.trans (path_take _ 12)
  apply l.trans
  have e : ((expand w6 1).take 12).values = [1,3,4,2,5,8,10,4,9,14,17,23] := by
    change (expand w6 1).values.take 12 = _
    rw [values6]
    rfl
  exact lower (x:=11) (n:=23) (y:=10) e rfl rfl (by decide) (by decide)

theorem path : ExpansionPath (ZeroY.Expr.seed 3) theta :=
  path0.trans (path1.trans (path2.trans (path3.trans (path4.trans (path5.trans path6)))))

def point : GeneratedExpr := ⟨theta,3,path⟩
def term (m : ℕ) : GeneratedExpr := ⟨expand theta m,3,path.tail m⟩
theorem point_values : point.val.values = [1,3,4,2,5,8,10,4,9,14,17,10] := rfl

#print axioms point
#print axioms theta_step

end OneY.WeakTR
