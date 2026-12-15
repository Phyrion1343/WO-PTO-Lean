import OneYTruth.BareGap.Language

/-! The source condition of a copied edge and the entire increasing map are expressed by first-order formulas. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}

namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}

variable {L : Names r} {R : RawModel W} (J : View L R)

def edge (L : Names r) (z : E) (i : Fin r) (a x y : E) :=
  atom L (some (L.edge i)) z (.pair a (.pair x y))

def task (L : Names r) (z t h : E) :=
  atom L (some L.work) z (.pair t h)

def alive (L : Names r) (z : E) := atom L (some L.mark) z z

theorem real_edge (σ : ℕ → N) (z : E) (i : Fin r) (a x y : E) :
    (edge L z i a x y).Real W P σ ↔ J.board.edge (val J σ z) i
      (val J σ a) (val J σ x) (val J σ y) := real_test J _ _ _ _

theorem real_task (σ : ℕ → N) (z t h : E) :
    (task L z t h).Real W P σ ↔ J.board.work (val J σ z) (val J σ t) (val J σ h) :=
  real_test J _ _ _ _

theorem real_alive (σ : ℕ → N) (z : E) :
    (alive L z).Real W P σ ↔ J.board.mark (val J σ z) := real_test J _ _ _ _

def width (z : E) := E.app .width z
def idx (x : E) := E.app .get (.pair (.var 7) x)
def ltF (L : Names r) := atom L (some lessIndex)
def leF (L : Names r) (x y : E) := (ltF L y x).neg

theorem real_ltF (σ : ℕ → N) (x y : E) :
    (ltF L x y).Real W P σ ↔ val J σ x < val J σ y := by
  rw [ltF,real_test J,R.less]
theorem real_leF (σ : ℕ → N) (x y : E) :
    (leF L x y).Real W P σ ↔ val J σ x ≤ val J σ y := by
  rw [leF,Real,real_ltF J,not_lt]
theorem val_width (σ : ℕ → N) (z : E) :
    val J σ (width z) = J.board.width (val J σ z) := rfl
theorem val_idx (σ : ℕ → N) (x : E) :
    val J σ (idx x) = R.M.atIndex (σ 7) (val J σ x) := R.get _ _


-- Slots 0, 1, 2, 3 name the input, output, remaining time and intermediate state.
-- Slots 4–7 name the price anchor, copying point, endpoint and index graph.
-- Slots 8–13 are bound locally when comparing edges.
def fromF (L : Names r) (d : ℕ) (k i : Fin r) : Fml :=
  (alt (.and (ltF L (.var 10) (.var 6))
      (edge L (.var 0) i (.var 8) (.var 9) (.var 10)))
      (alt (.ex 11 (.ex 12 (.ex 13 (.and (edge L (.var 0) i (.var 11) (.var 12) (.var 13))
      (.and (atom L none (.var 9) (idx (.var 12)))
      (.and (atom L none (.var 10) (idx (.var 13)))
      (leF L (.var 8) (idx (.var 11)))))))))
      (.and (edge L (.var 0) i (.var 8) (.var 9) (.var 6))
      (.and (alt (flag (i < k))
      (.and (flag (i = k))
      (.and (flag (i.val < d))
      (ltF L (.var 8) (.var 4)))))
      (alt (atom L none (.var 10) (idx (.var 5)))
      (.ex 11 (.ex 13 (.and (edge L (.var 0) i (.var 11) (.var 5) (.var 13))
      (.and (atom L none (.var 10) (idx (.var 13)))
      (leF L (.var 8) (idx (.var 11))))))))))))

set_option linter.unusedSimpArgs false in
theorem pure_from (L : Names r) (d : ℕ) (k i : Fin r) : (fromF L d k i).Pure := by
  simp [fromF,edge,task,alive,ltF,leF,pure_atom,all',arr,alt,Fml.Pure,pure_flag,pure_every,pure_some]

set_option linter.unusedSimpArgs false in
theorem real_from (σ : ℕ → N) (d : ℕ) (k i : Fin r) :
    (fromF L d k i).Real W P σ ↔ J.board.Source d (σ 0) k (σ 4) (σ 5) (σ 6)
      (R.M.atIndex (σ 7)) i (σ 8) (σ 9) (σ 10) := by
  simp (disch := decide) [fromF,Board.Source,Cheap,real_all,real_arr,real_alt,real_every,real_some,real_flag,Real,
    real_task J,real_alive J,real_edge J,real_leF J,real_ltF J,real_eq J,real_test J,val_width,
    val_idx,val_num,val,Op.act,Fin.val_ofNat,Function.update_self,Function.update_of_ne]

def copyF (L : Names r) (d : ℕ) (k : Fin r) : Fml :=
  (.and (edge L (.var 0) k (.var 4) (.var 5) (.var 6))
      (.and (alive L (.var 3))
      (.and (all' 9 (arr (ltF L (.var 9) (width (.var 0))) (ltF L (idx (.var 9)) (width (.var 3)))))
      (.and (all' 9 (all' 10 (arr (ltF L (.var 9) (.var 10)) (arr (ltF L (.var 10) (width (.var 0))) (ltF L (idx (.var 9)) (idx (.var 10)))))))
      (.and (all' 9 (arr (ltF L (.var 9) (.var 5)) (atom L none (idx (.var 9)) (.var 9))))
      (.and (atom L none (idx (.var 5)) (.var 6))
      (.and (all' 10 (arr (leF L (.var 6) (.var 10)) (arr (ltF L (.var 10) (width (.var 3))) (.ex 13 (.and (leF L (.var 5) (.var 13))
      (.and (ltF L (.var 13) (width (.var 0)))
      (atom L none (idx (.var 13)) (.var 10))))))))
      (every fun i => (all' 8 (all' 9 (all' 10 (arr (edge L (.var 3) i (.var 8) (.var 9) (.var 10)) (fromF L d k i)))))))))))))

set_option linter.unusedSimpArgs false in
theorem pure_copy (L : Names r) (d : ℕ) (k : Fin r) : (copyF L d k).Pure := by
  simp [copyF,pure_from,edge,task,alive,ltF,leF,pure_atom,all',arr,alt,Fml.Pure,pure_flag,pure_every,pure_some]

set_option linter.unusedSimpArgs false in
theorem real_copy (σ : ℕ → N) (d : ℕ) (k : Fin r) :
    (copyF L d k).Real W P σ ↔ J.board.Copy d (σ 0) (σ 3) k (σ 4) (σ 5) (σ 6)
      (R.M.atIndex (σ 7)) := by
  simp (disch := decide) only [copyF,real_from J,real_all,real_arr,real_alt,real_every,real_some,real_flag,Real,
    real_task J,real_alive J,real_edge J,real_leF J,real_ltF J,real_eq J,real_test J,val_width,
    val_idx,val_num,val,Op.act,Fin.val_ofNat,Function.update_self,Function.update_of_ne]
  exact ⟨fun ⟨a,b,c,e,f,g,h,i⟩ => ⟨a,b,c,e,f,g,h,i⟩,
    fun h => ⟨h.paid,h.stays,h.slot,h.strict,h.pin,h.cut,h.onto,h.recover⟩⟩

#print axioms real_copy
end Syntax

end OneY.PairPTO.ACA.Geo.Mixed
