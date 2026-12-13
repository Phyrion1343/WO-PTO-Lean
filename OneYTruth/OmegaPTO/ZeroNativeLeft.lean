import OneYTruth.OmegaPTO.ZeroNativeSlice

/-! Literal coordinates before the new boundary, below-control
crossings, and preserved paths on the right. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}

namespace Slice
variable (z : Slice s x v N) {β : Row} {c u : Fin (Frame.ofMountain z.A).width}
    (p : RowStep z.word.val z.ha β c u)
local notation "F" => Frame.ofMountain z.A
local notation "G" => Frame.ofMountain p.B

def keep (a : Nat) : Fin (G).width :=
  if h : a < s.n then ⟨(z.D.C a).val,(z.lt h).trans_le (by
    change z.front.length ≤ p.B.size
    rw [p.width]
    exact Nat.le_add_right _ _)⟩
  else p.j

theorem keep_val {a} (l : a < s.n) : (z.keep p a).val = (z.D.C a).val := by
  rw [keep,dif_pos l]

theorem keep_path {a b : Nat} {α : Row} (l : b < s.n) (ab : a < b)
    (h : Path (Frame.ofMountain z.A) α (z.D.C a) (z.D.C b)) :
    Path G α (z.keep p a) (z.keep p b) := by
  obtain ⟨i,j,e,f,q⟩ := p.frozen h (z.lt l)
  rw [show i = z.keep p a from Fin.ext (e.trans (z.keep_val p (ab.trans l)).symm),
      show j = z.keep p b from Fin.ext (f.trans (z.keep_val p l).symm)] at q
  exact q

theorem cross {a : Nat} {α : Row} (l : a < s.n) (lt : α < β)
    (h : Path (Frame.ofMountain z.A) α (z.D.C a) u) :
    Path G α (z.keep p a) (p.rightCol c) := by
  obtain ⟨w,e,q⟩ := p.lower _ _ lt h
  rw [p.mapped_cut,← (show w = z.keep p a from Fin.ext (e.trans (z.keep_val p l).symm))]
  exact q

theorem before {a b : Nat} (ca : c = z.D.C b) (ab : a < b) (l : b < s.n) :
    z.keep p a = p.rightCol (z.D.C a) := by
  have low : (z.D.C a).val < c.val := by
    rw [ca]
    exact (z.D.chain ab l).lt (build_normal_of_success z.ha).toOrdered
  apply Fin.ext
  rw [z.keep_val p (ab.trans l),p.col_val (z.lt (ab.trans l)),old_lt low]

theorem graft {a : Nat} {α : Row} (l : a < s.n)
    (h : Path (Frame.ofMountain z.A) α (z.D.C a) c) :
    Path G α (z.keep p a) p.j := by
  obtain ⟨w,e,q⟩ := p.atRoot _ _ h
  rw [← (show w = z.keep p a from Fin.ext (e.trans (z.keep_val p l).symm))]
  exact q

end Slice
end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Slice.cross
