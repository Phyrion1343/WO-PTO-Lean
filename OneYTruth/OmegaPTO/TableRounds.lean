import OneYTruth.OmegaPTO.TablePairCuts
import OneYTruth.OmegaPTO.HelperWork

/-!
# Issuing the unique foreign ticket in three native cuts

Each step first trims to the next helper. The temporary progress is
retained in the shared prefix. Only one helper per cut is consumed,
and all three resulting transitions are genuine generated descents.
-/
namespace OmegaY.PTO.Table.Ledger.Work
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (GeneratedExpr Desc)
variable {K r n k c u x m N : Nat} {M : Table K} {H : Word K} {j : Fin K}
  {v : GeneratedExpr}

private theorem after_trim {a b c : Dynamics.Expr} (p : Dynamics.Path a b) (d : Desc c b) :
    Desc c a := by
  rcases p.eq_or_desc with eq|q
  · exact eq ▸ d
  · exact d.trans q

theorem advance (s : Work K r n M x (N+1) v) (pay : Payment r n M c u k H)
    (st : s.tracks.Round k c H j m) (lt : m < 2) :
    ∃ (w : GeneratedExpr) (z : Work K r n M x N w),
      Desc w.val v.val ∧ z.tracks.Round k c H j (m+1) := by
  obtain ⟨_,p,path,e,sh⟩ := s.window
  have nf := build_normal_of_success s.run
  have ng := build_normal_of_success p.run
  obtain ⟨q,f,X,Y,b,g⟩ := e.round nf ng sh pay st
  obtain ⟨step⟩ := p.cut b.third b.body.tag
  obtain ⟨_,z,r⟩ := Tracks.advance_pair pay q b g lt step (p.tail.lt ng) p.word p.dim
  exact ⟨_,p.next step z,after_trim path step.copied,r⟩

theorem close (s : Work K r n M x (N+1) v) (pay : Payment r n M c u k H)
    (st : s.tracks.Round k c H j 2) :
    ∃ (w : GeneratedExpr) (z : Work K r n M x N w),
      Desc w.val v.val ∧ z.D.Prepared k c u H := by
  obtain ⟨_,p,path,e,sh⟩ := s.window
  have nf := build_normal_of_success s.run
  have ng := build_normal_of_success p.run
  obtain ⟨q,f,X,Y,b,g⟩ := e.round nf ng sh pay st
  obtain ⟨step⟩ := p.cut b.second b.body.left
  obtain ⟨_,z,r⟩ := Tracks.advance_last pay q b g step (p.tail.lt ng) p.word p.dim
  exact ⟨_,p.next step z,after_trim path step.copied,r⟩

theorem issue (s : Work K r n M x (N+3) v) (pay : Payment r n M c u k H)
    (q : s.D.Foreign k c H j) :
    ∃ (w : GeneratedExpr) (z : Work K r n M x N w),
      Desc w.val v.val ∧ z.D.Prepared k c u H := by
  obtain ⟨_,a,d,h⟩ := s.advance pay (s.tracks.begin_round pay q) (by decide)
  obtain ⟨_,b,e,g⟩ := a.advance pay h (by decide)
  obtain ⟨w,z,f,v⟩ := b.close pay g
  exact ⟨w,z,(f.trans e).trans d,v⟩

end OmegaY.PTO.Table.Ledger.Work
#print axioms OmegaY.PTO.Table.Ledger.Work.issue

