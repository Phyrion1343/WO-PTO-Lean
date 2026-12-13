import OneYTruth.OmegaPTO.ZeroNativeLeft

/-! Ordered physical positions after an ordinary payment. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}
namespace Slice
variable (z : Slice s x v N) (d : s.Move)
    (p : RowStep z.word.val z.ha (layer d.i) (z.D.C d.c) (z.D.C d.u))
local notation "G" => Frame.ofMountain p.B


def assign (a : Nat) : Fin (G).width :=
  if a < d.u then z.keep p a else p.rightCol (z.D.C (a-(d.u-d.c)))

theorem low {a : Nat} (h : a < d.u) : z.assign d p a = z.keep p a := if_pos h

theorem old_pos {a : Nat} : z.assign d p (old d.c d.u a) = p.rightCol (z.D.C a) := by
  rcases lt_or_ge a d.c with l|l
  · rw [old_lt l,z.low d p (l.trans d.cu)]
    exact z.before p rfl l (d.cu.trans d.un)
  · have := d.cu
    rw [old_ge l,assign,if_neg (by omega),Nat.add_sub_cancel]

theorem left_cross {a : Nat} (l : a < d.u) :
    Path G secondRow (z.assign d p a) (p.rightCol (z.D.C d.c)) := by
  rw [z.low d p l]
  exact z.cross p (l.trans d.un) (increasing (show 2 < d.i+3 by omega)) (z.D.chain l d.un)

theorem paid_chain {a b : Nat} (lt : a < b) (bn : b < d.result.n) :
    Path G secondRow (z.assign d p a) (z.assign d p b) := by
  change b < s.n+(d.u-d.c) at bn
  rcases Pack.old_or_fresh d.cu (x:=b) with l|⟨j,cj,rfl⟩
  · rw [z.low d p (lt.trans l),z.low d p l]
    exact z.keep_path p (l.trans d.un) lt (z.D.chain lt (l.trans d.un))
  have jn : j < s.n := by rw [old_ge cj] at bn; omega
  rw [z.old_pos]
  rcases Pack.old_or_fresh d.cu (x:=a) with e|⟨i,_,rfl⟩
  · have path := z.left_cross d p e
    rcases lt_or_eq_of_le cj with l|rfl
    · exact path.trans (p.stable_path (stable (i:=d.i+2) p 1) (z.lt jn) (z.D.chain l jn))
    · exact path
  · rw [z.old_pos]
    exact p.stable_path (stable (i:=d.i+2) p 1) (z.lt jn)
      (z.D.chain ((old_strict _ _).lt_iff_lt.mp lt) jn)

theorem paid_terminal {a : Nat} (an : a < d.result.n) :
    Path G floorRow (z.assign d p a) (p.rightCol z.D.t) := by
  change a < s.n+(d.u-d.c) at an
  rcases Pack.old_or_fresh d.cu (x:=a) with l|⟨j,cj,rfl⟩
  · exact ((z.left_cross d p l).at_bottom (build_normal_of_success p.run)).trans
      (p.right_bottom z.terminal_lt (z.D.terminal (d.cu.trans d.un)))
  · rw [z.old_pos]
    rw [old_ge cj] at an
    exact p.right_bottom z.terminal_lt (z.D.terminal (by omega))

theorem paid_short {a : Nat} (l : a ≤ d.result.pos x) :
    Path G secondRow (z.assign d p a) (p.rightCol z.D.t) := by
  rw [d.position z.D.live] at l
  rcases lt_or_ge a d.c with e|e
  · rw [← old_lt (u:=d.u) e,z.old_pos]
    rw [← old_lt (u:=d.u) e] at l
    exact p.stable_path (stable (i:=d.i+2) p 1) z.terminal_lt
      (z.D.short ((old_strict _ _).le_iff_le.mp l))
  rcases Pack.old_or_fresh d.cu (x:=a) with t|⟨j,_,rfl⟩
  · have h : d.c ≤ s.pos x := le_of_not_gt (fun h => by rw [old_lt h] at l; omega)
    exact (z.left_cross d p t).trans (p.stable_path (stable (i:=d.i+2) p 1) z.terminal_lt
      (z.D.short h))
  · rw [z.old_pos]
    exact p.stable_path (stable (i:=d.i+2) p 1) z.terminal_lt
      (z.D.short ((old_strict _ _).le_iff_le.mp l))

end Slice
end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Slice.paid_chain
#print axioms OmegaY.PTO.Zero.Native.Slice.paid_short
