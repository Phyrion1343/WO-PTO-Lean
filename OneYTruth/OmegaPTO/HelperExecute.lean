import OneYTruth.OmegaPTO.HelperReset
import OneYTruth.OmegaPTO.RowPayment

namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion Helpers
open Expansion.Dynamics (GeneratedExpr Desc)
noncomputable section

variable {A B : Mountain} {L K r n x y i : Nat} {M : Table K}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {D : Ledger (Frame.ofMountain A) r n M} {t : Fin (Frame.ofMountain A).width} {u : Fin (Frame.ofMountain B).width}

namespace Work
variable {v : GeneratedExpr} {N c a k : Nat} {H : Word K}

def limit (s : Work K r n M x (N+3) v) (E : Ledger (Frame.ofMountain s.A) r n M)
    (p : Tracks E s.t x) : Work K r n M x N v :=
  ⟨_,s.run,s.dim,E,s.t,p,
    ⟨fun i => s.reserve.atCol (Fin.castLE (Nat.le_add_right _ 3) i),fun i => s.reserve.after (Fin.castLE (Nat.le_add_right _ 3) i),
      fun {_ _} l => s.reserve.line l⟩⟩

theorem execute (s : Work K r n M x (N+1) v) (pay : Payment r n M c a k H)
    (ready : s.D.Prepared k c a H) :
    ∃ w : GeneratedExpr, Nonempty (Work K r (n+(a-c)) (fire M c a k H) (old c a x) N w) ∧
      Desc w.val v.val := by
  obtain ⟨w,p,path,same,_⟩ := s.window
  have pos := p.tracks.positive
  let b : Fin K := ⟨K-1,by omega⟩
  have bk : b.val+1 = K := Nat.sub_add_cancel pos
  have cross : PTO.Path (Frame.ofMountain p.A) (p.D.beta k H c b) (p.D.C c) (p.D.C a) :=
    p.D.exact_path pay.kr pay.cu pay.un pay.pay b bk
  obtain ⟨d⟩ := p.cut (p.tracks.semantic pay.un) cross
  obtain ⟨E,⟨q⟩⟩ := p.tracks.payment pay bk (same.prepared ready) d
    (p.tail.lt (build_normal_of_success p.run)) p.word p.dim
  exact ⟨_,⟨p.next d q⟩,desc_path path d.copied⟩

end Work
end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.Work.execute
