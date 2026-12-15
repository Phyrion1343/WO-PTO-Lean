import OneYTruth.BareGap.RulesFormula
import OneYTruth.BareGap.Width
import OneYTruth.ACA.RawInstance

/-! Interpretations of the board on the natural numbers and in the old head. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}

namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}


open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
variable {L : Names r} {R : RawModel W} (J : View L R)

theorem fn_of (R : RawModel W) {u : N → N} {i : ℕ} (e : W i = fun x y => u x = y) :
    Fn R.M u := by
  have b : Bin R.M (W i) := R.relation i
  rw [e] at b
  exact R.M.graph b

theorem isInternal : J.board.Internal R.M := by
  refine ⟨fn_of R J.w,R.relation _ R.M.ident R.M.ident,?_,?_⟩
  · intro i z a x y Z A X Y
    simp only [View.board,R.p]
    exact R.relation _ Z (A.pair (X.pair Y))
  · intro z t h Z T H
    simp only [View.board,R.p]
    exact R.relation _ Z (T.pair H)

open Standard
theorem board_eq {m : ℕ} {L : Names (d+m)} (I : View L RawModel.standardModel)
    (a : I.width = (board d m).width)
    (b : standard L.mark = marked d m)
    (c : ∀ i, standard (L.edge i) = fact (d := d) (m := m) i)
    (e : standard L.work = tasks d) :
    I.board = board d m := by
  unfold View.board
  rw [a,b,e]
  have t : RawModel.standardModel.pair = Nat.pair := rfl
  simp only [t,c,fact,tasks,Nat.unpair_pair]
  rfl

theorem num_eq (m : ℕ) : Start.numeral RawModel.full m = m := by
  induction m with
  | zero => rfl
  | succ m h => exact congrArg Nat.succ h

theorem enter_standard {m : ℕ} {L : Names (d+m)} (I : View L RawModel.standardModel)
    (p : I.board = board d m)
    (q : I.root = Codes.root (d+1)) (t : I.state = (Codes.machine (d+1)).state)
    (b : standard L.sub = Codes.Sub (d+1))
    (c : standard L.child = Codes.Child (d+1))
    (f : some L.dom = Bare.domainCode (d+1) m)
    (e : standard L.step = Codes.step (d+1)) : Entry I m := by
  unfold Entry
  rw [p,q,t,b,c,e]
  refine ⟨?_,fun _ _ h => (Codes.machine (d+1)).sound h⟩
  intro n x h l
  have dom : Descent.inside standard (Bare.domainCode (d+1) m) x := by rw [← f]; exact l
  rw [Bare.domain_eq] at dom
  have hn : n = m := (Codes.sub_root.mp h).trans dom
  subst n
  change (board d m).mark ((Codes.machine (d+1)).state ((Codes.machine (d+1)).root m)) ∧
    (board d m).width ((Codes.machine (d+1)).state ((Codes.machine (d+1)).root m)) =
      Start.numeral RawModel.full m
  rw [num_eq,(Codes.machine (d+1)).begin_at]
  exact ⟨(init d m).1,(init d m).2.1⟩

#print axioms enter_standard
end Syntax

end OneY.PairPTO.ACA.Geo.Mixed
