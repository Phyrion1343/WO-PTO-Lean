import OneYTruth.OmegaPTO.ZeroNativeBoard

/-! Restricting every path of a finite board to a shared prefix. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}

namespace Window
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B

variable {j : Fin (Frame.ofMountain A).width} {k : Fin (Frame.ofMountain B).width}

theorem transfer (nf : (F).Normal) (ng : (G).Normal)
    (D : Board F s x) (h : Shared A B (j.val+1)) (e : k.val = j.val) (low : D.t ≤ j) :
    ∃ E : Board G s x, E.t.val = D.t.val ∧ ∀ z, z < s.n → (E.C z).val = (D.C z).val := by
  let move := fun a : Fin (F).width =>
    if l : a ≤ j then (⟨a.val,by have := k.isLt; rw [Fin.le_def] at l; omega⟩ : Fin (G).width) else k
  have pos {a} (l : a ≤ j) : (move a).val = a.val := by simp [move,l]
  have path {α a b} (l : b ≤ j) (p : Path F α a b) : Path G α (move a) (move b) := by
    obtain ⟨u,w,cu,cw,q⟩ := h.path nf ng p (Nat.lt_succ_of_le l)
    rw [show u = move a from Fin.ext (cu.trans (pos ((p.lt nf.toOrdered).le.trans l)).symm),
        show w = move b from Fin.ext (cw.trans (pos l).symm)] at q
    exact q
  have bd {a} (l : a < s.n) : D.C a ≤ j := ((D.terminal l).lt nf.toOrdered).le.trans low
  exact ⟨⟨move ∘ D.C,move D.t,D.live,fun {_ _} l q => path (bd q) (D.chain l q),
    fun {_} l => path low (D.terminal l),fun {_} l => path low (D.short l),
    fun {_ _ _ _} a => path (bd (s.good.valid a).2.2.2) (D.link a)⟩,
    pos low,fun _ l => pos (bd l)⟩

theorem reserve {t : Fin (F).width} {u : Fin (G).width}
    (nf : (F).Normal) (ng : (G).Normal)
    (R : Reserve F t (N+1)) (h : Shared A B ((R.atCol (Fin.last N)).val+1))
    (e : u.val = t.val) :
    ∃ S : Reserve G u (N+1), (S.atCol (Fin.last N)).val = (R.atCol (Fin.last N)).val := by
  have b (i : Fin (N+1)) : (R.atCol i).val < (R.atCol (Fin.last N)).val+1 := by
    rcases lt_or_eq_of_le (Fin.le_last i) with l|rfl
    · exact Nat.lt_succ_of_lt ((R.line l).lt nf.toOrdered)
    · exact Nat.lt_succ_self _
  choose a d ca cd p using fun i => h.path nf ng (R.after i) (b i)
  refine ⟨⟨d,?_,?_⟩,cd _⟩
  · intro i
    rw [← (Fin.ext ((ca i).trans e.symm) : a i = u)]
    exact p i
  · intro i j l
    obtain ⟨g,w,cg,cw,q⟩ := h.path nf ng (R.line l) (b j)
    rw [show g = d i from Fin.ext (cg.trans (cd i).symm),
      show w = d j from Fin.ext (cw.trans (cd j).symm)] at q
    exact q

end Window
end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Window.reserve
