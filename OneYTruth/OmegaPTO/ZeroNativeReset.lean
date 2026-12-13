import OneYTruth.OmegaPTO.ZeroNativeLeft
import OneYTruth.OmegaPTO.HelperSupply

/-! At a reset the semantic roles use the unshifted copy. The new
sentinel is the shifted old mark and has a genuine second-row path
to the shifted old sentinel. This last path starts the next reserve. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}

namespace Slice
variable (z : Slice s x v N)
    (p : RowStep z.word.val z.ha secondRow (z.D.C (s.pos x)) z.D.t)
local notation "G" => Frame.ofMountain p.B

def restart (hy : y < s.n) (lt : s.pos y < s.pos x) : Board G s y where
  C := z.keep p
  t := p.j
  live := hy
  chain := fun {_ _} l b => z.keep_path p b l (z.D.chain l b)
  terminal := by
    intro a l
    rw [← p.mapped_cut]
    exact z.cross p l (Row.lt_bump _ _) (z.D.terminal l)
  short := by
    intro a l
    have hn := s.slot z.D.live
    have ax := lt_of_le_of_lt l lt
    exact z.graft p (ax.trans hn) (z.D.chain ax hn)
  link := by
    intro i t a b h
    exact z.keep_path p (s.good.valid h).2.2.2 (s.good.valid h).2.2.1 (z.D.link h)

theorem new_gap :
    Path G secondRow p.j (p.rightCol z.D.t) := by
  rw [← p.mapped_cut]
  exact p.stable_path (.inl le_rfl) z.terminal_lt (z.D.short le_rfl)

end Slice

theorem Loaded.reset (l : Loaded s x v (N+1)) (hy : y < s.n) (lt : s.pos y < s.pos x) :
    ∃ u, Marked s y u ∧ Desc u.val v.val := by
  obtain ⟨z⟩ := l.slice
  obtain ⟨p⟩ := z.reset
  exact ⟨z.output p,⟨p.B,z.restart p hy lt,_,p.run,z.new_gap p⟩,z.strict p⟩

theorem Marked.load (h : Marked s x v) (N : Nat) :
    ∃ u, Loaded s x u (N+1) ∧ Desc u.val v.val := by
  obtain ⟨A,D,j,ha,q⟩ := h
  obtain ⟨u,B,k,d,hb,sh,eq,R⟩ := Helpers.supply (s:=v) ha q N
  obtain ⟨E,e,_⟩ := Window.transfer (build_normal_of_success ha) (build_normal_of_success hb)
    D sh eq le_rfl
  have tk : E.t = k := Fin.ext (e.trans eq.symm)
  rw [← tk] at R
  exact ⟨u,⟨B,E,hb,R⟩,d⟩

end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Loaded.reset
#print axioms OmegaY.PTO.Zero.Native.Marked.load
