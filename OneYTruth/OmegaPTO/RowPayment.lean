import OneYTruth.OmegaPTO.RowOwners

/-! Ordinary payments and the associated change in the marked label.
This is the one-step track theorem for the finite table simulation. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion
open Public

variable {K r n x i j k c u : Nat} {M : Table K} {front : List Nat} {last : Nat} {A : Mountain}
  {v : Dynamics.Expr} {ha : build (front ++ [last]) = .ok A}
  {β : Row} {t a b : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M} {H : Word K}
  {s : Tracks D t x} {p : RowStep v ha β (D.C c) (D.C u)}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain p.B
local notation "R" => p.rightCol
local notation "L" => localCol p
local notation "h" => p.rightRow
local notation "N" => n+(u-c)
local notation "M₁" => fire M c u k H

theorem transfer {E : Ledger (Frame.ofMountain p.B) r (n+(u-c)) (fire M c u k H)} (g : Merged s p E) :
    Nonempty (Tracks E (R t) (old c u x)) := by
  have mark : old c u x < n+(u-c) := by
    have := s.mark
    unfold old
    split <;> omega
  refine ⟨⟨s.positive,g.disc,mark,Kept s p,Merged.price s p,?_,
    fun {_} => g.ok.short,fun {_ _} => g.ok.pair,?_,fun {_} => g.ok.sent,?_,
    fun {_ _} => g.kept,fun {_ _} => g.packages⟩⟩
  · intro i l
    rcases lt_or_ge i u with iu|iu
    · rw [Merged.price,if_pos iu]
      exact g.ok.local_technical (iu.trans g.pay.un) (g.left iu)
    obtain ⟨j,_,jn,rfl⟩ := tail_old g.pay.cu iu l
    rw [g.right,g.price_high jn]
    exact g.ok.technical jn
  · intro i a l f lt
    rcases lt_or_ge i u with iu|iu
    · rw [Merged.price,if_pos iu]
      exact g.ok.local_full g.pay g.band iu (g.left iu) f lt
    obtain ⟨j,_,jn,rfl⟩ := tail_old g.pay.cu iu l
    rw [g.right] at lt
    rw [g.right,g.price_high jn]
    exact g.ok.full jn f lt
  · intro i l
    rcases lt_or_ge i u with iu|iu
    · exact g.ok.local_mark g.pay iu l (g.left iu)
    obtain ⟨j,_,_,rfl⟩ := tail_old g.pay.cu iu (l.trans_lt mark)
    rw [g.right]
    exact g.ok.marked ((old_strict c u).le_iff_le.mp l)


def refresh {J : Frame} {D E : Ledger J r n M} {t : Fin J.width}
    (s : Tracks D t x) (d : E.Disciplined) (e : D.Refresh E) : Tracks E t x where
  positive := s.positive
  disc := d
  mark := s.mark
  field := s.field
  gear := s.gear
  technical := by rw [e.C]; exact s.technical
  short := s.short
  pair := s.pair
  full := by rw [e.C]; exact s.full
  sent := s.sent
  marked := by rw [e.C]; exact s.marked
  head := fun {_ _} a => s.head (e.reuse a)
  pack := by
    intro i b r'
    obtain ⟨f,X,Y,hf,g,q,m,w⟩ := s.pack (e.reuse r')
    exact ⟨f,X,Y,hf,g,q,m,fun {_ _} z lt => w (e.reuse z) lt⟩

theorem payment (s : Tracks D t x) (pay : Payment r n M c u k H) {b : Fin K}
    (lastKey : b.val+1=K) (ready : D.Prepared k c u H)
    (step : RowStep v ha (D.beta k H c b) (D.C c) (D.C u))
    (tail : t.val < front.length) (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K) :
    ∃ E : Ledger (Frame.ofMountain step.B) r (n+(u-c)) (fire M c u k H),
      Nonempty (Tracks E (step.rightCol t) (old c u x)) := by
  have z := s.ordinary pay lastKey step tail
  obtain ⟨E,disc,left,right,roles⟩ := OmegaY.PTO.Table.Ledger.payment pay lastKey step s.disc ready z.fits ev dim
  exact ⟨E, transfer (s:=s) (p:=step) (E:=E) ⟨z,pay,(s.price_bounds pay b).1,disc,left,right,roles⟩⟩

end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.payment
