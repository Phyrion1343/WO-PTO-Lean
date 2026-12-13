import OneYTruth.OmegaPTO.HelperWork
import OneYTruth.OmegaPTO.RowStart
import OneYTruth.OmegaPTO.PublicInitial

namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion Helpers
open Expansion.Dynamics (GeneratedExpr Desc)
noncomputable section

variable {A B : Mountain} {L K r n x y i : Nat} {M : Table K}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {D : Ledger (Frame.ofMountain A) r n M} {t : Fin (Frame.ofMountain A).width} {u : Fin (Frame.ofMountain B).width}

variable {v : GeneratedExpr} {N : Nat}

def Marked (K r n : Nat) (M : Table K) (x : Nat) (v : GeneratedExpr) : Prop :=
  ∃ (A : Mountain) (D : Ledger (Frame.ofMountain A) r n M)
    (t j : Fin (Frame.ofMountain A).width),
    build v.val.val = .ok A ∧ MountainKeyDimension A K ∧ Nonempty (Tracks D t x) ∧
      PTO.Path (Frame.ofMountain A) Public.second t j

theorem begin_seven (pos : 0 < K) (r : Nat) :
    ∃ (v : GeneratedExpr) (N : Nat), Marked K r 7 (complete K) 6 v ∧
      Desc v.val (child (root (K+1)) N).val := by
  obtain ⟨v,m,A,d,h,k,⟨p⟩⟩ := Public.initial pos r 7
  have vt : p.v ≤ p.t := by rw [Fin.le_def,p.anchor,p.sentinel]; omega
  have tw : p.t < p.w := by rw [Fin.lt_def,p.succ1]; omega
  exact ⟨v,m,⟨A,p.S.ledger,p.t,p.w,h,k,p.tracks 6 (by decide),(p.pair vt tw).2⟩,d⟩

theorem Marked.ready (s : Marked K r n M x v) (N : Nat) :
    ∃ w : GeneratedExpr, Nonempty (Work K r n M x (N+1) w) ∧ Desc w.val v.val := by
  obtain ⟨A,D,t,j,h,k,⟨p⟩,g⟩ := s
  obtain ⟨w,B,u,d,b,sh,e,⟨res⟩⟩ := Helpers.supply h g N
  have size : t.val+1 ≤ (Frame.ofMountain B).width := e.symm.trans_lt u.isLt
  obtain ⟨E,q,_⟩ := p.keep (build_normal_of_success h) (build_normal_of_success b)
    sh k size (Nat.lt_succ_self _) e
  exact ⟨w,⟨⟨_,b,path_dim (.of_desc d) h b k,E,u,q,res⟩⟩,d⟩

theorem desc_path {a b c : Dynamics.Expr} (p : Dynamics.Path a b) (d : Desc c b) :
    Desc c a := by
  rcases p.eq_or_desc with e|s
  · exact e ▸ d
  · exact d.trans s

theorem Work.reset (s : Work K r n M x (N+1) v) (l : y < x) :
    ∃ w : GeneratedExpr, Marked K r n M y w ∧ Desc w.val v.val := by
  obtain ⟨w,p,path,_,_⟩ := s.window
  have nf := build_normal_of_success p.run
  have mark := p.tracks.marked (i:=x) le_rfl
  obtain ⟨d⟩ := row_step w.property p.word p.run p.tail.endcol mark p.tail.edge
  have ng := build_normal_of_success d.run
  have h := p.tail.lt nf
  have fresh := d.stable_path (a:=Public.first) (.inl le_rfl) h mark
  rw [d.mapped_cut] at fresh
  have lt : p.t.val ≤ d.j.val := by rw [d.boundary]; exact h.le
  have yn := l.trans p.tracks.mark
  obtain ⟨E,q,_⟩ := p.tracks.rebase (u:=d.j) nf ng d.shared p.dim d.j.isLt.le lt yn
    (fun {_} f => d.lower _ _ (Row.lt_bump _ _) (p.tracks.sent f))
    (fun {i} e => d.atRoot _ _ (p.tracks.pair (p.tracks.semantic (e.trans_lt yn))
      (p.tracks.semantic p.tracks.mark) (p.D.pos (e.trans_lt l) p.tracks.mark)))
  exact ⟨⟨_,d.standard⟩,⟨_,E,d.j,_,d.run,d.right_dim p.word p.dim,⟨q⟩,fresh⟩,
    desc_path path d.copied⟩

end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.Work.reset

