import OneYTruth.OmegaPTO.ZeroNativePosition

/-! Ordinary payments retain all old atoms, copy the interior and
extend every eligible lower colour to the new boundary. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}
namespace Slice
variable (z : Slice s x v N) (d : s.Move)
    (p : RowStep z.word.val z.ha (layer d.i) (z.D.C d.c) (z.D.C d.u))
local notation "G" => Frame.ofMountain p.B


theorem paid_link {i q a b} (h : d.result.A i q a b) :
    Path G (layer i) (z.assign d p a) (z.assign d p b) := by
  obtain ⟨_,t,base,_⟩ := (show Fair.fire s.A d.i d.key d.c d.u i q a b from h)
  cases base with
  | retain e =>
    rw [z.old_pos,z.old_pos]
    exact p.stable_path (stable (i:=d.i+2) p (i+2)) (z.lt (s.good.valid e).2.2.2) (z.D.link e)
  | internal e l =>
    have ab := (s.good.valid e).2.2.1
    rw [z.low d p (ab.trans l),z.low d p l]
    exact z.keep_path p (l.trans d.un) ab (z.D.link e)
  | endpoint e l =>
    have au := (s.good.valid e).2.2.1
    have low : i < d.i := by
      rcases l with h|⟨_,lt⟩
      · exact h
      · exact (lt.ne (by funext z; exact Fin.elim0 z)).elim
    rw [z.low d p au,z.old_pos]
    exact z.cross p (au.trans d.un) (increasing (show i+3 < d.i+3 by omega)) (z.D.link e)

def advance : Board G d.result x where
  C := z.assign d p
  t := p.rightCol z.D.t
  live := z.D.live.trans d.grows
  chain := z.paid_chain d p
  terminal := z.paid_terminal d p
  short := z.paid_short d p
  link := z.paid_link d p

end Slice

theorem Loaded.pay (l : Loaded s x v (N+1)) (d : s.Move) :
    ∃ u, Loaded d.result x u N ∧ Desc u.val v.val := by
  obtain ⟨z⟩ := l.slice
  obtain ⟨p⟩ := z.pay d
  exact ⟨z.output p,⟨p.B,z.advance d p,p.run,⟨z.reserve p⟩⟩,z.strict p⟩

end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.Loaded.pay
