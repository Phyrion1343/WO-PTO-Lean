import OneYTruth.OmegaPTO.RowPack

/-! Physical fields on the literal branch. A cut keeps all fields
preceding the internal receiver in their original positions. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion
open Public

variable {K r n x i j : Nat} {M : Table K} {front : List Nat} {last : Nat} {A : Mountain}
  {v : Dynamics.Expr} {ha : build (front ++ [last]) = .ok A}
  {β : Row} {t c m a b u f X Y : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M}
  {s : Tracks D t x} {p : RowStep v ha β c m}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain p.B
local notation "R" => p.rightCol
local notation "h" => p.rightRow

def localCol (p : RowStep v ha β c m) (a : Fin (Frame.ofMountain A).width) :
    Fin (Frame.ofMountain p.B).width :=
  if l : a.val < p.j.val then ⟨a.val,l.trans p.j.isLt⟩ else p.j

namespace Safe
variable (z : Safe s p) {y w : Fin (Frame.ofMountain p.B).width}
include z

theorem local_val (fa : s.field a) : (localCol p a).val = a.val := by
  have low := (z.lim fa).trans_eq p.boundary.symm
  rw [localCol,dif_pos low]

theorem local_lt (fa : s.field a) (fb : s.field b) : localCol p a < localCol p b ↔ a < b := by
  rw [Fin.lt_def,z.local_val fa,z.local_val fb]
  rfl

theorem local_eq (fa : s.field a) (e : y.val = a.val) : y = localCol p a :=
  Fin.ext (e.trans (z.local_val fa).symm)

theorem right_eq (fa : s.field a) (l : a < c) : R a = localCol p a :=
  z.local_eq fa (z.early l)

theorem low_high (fa : s.field a) (fb : s.field b) (cb : c ≤ b) :
    localCol p a < R b := by
  rw [Fin.lt_def,z.local_val fa]
  exact (z.lim fa).trans_le (z.late fb cb)

theorem local_technical (l : i < n) (ey : y.val = (D.C i).val) : Technical G y (s.gear i) := by
  have nf := build_normal_of_success ha
  have nt := build_normal_of_success p.run
  have lim := (z.lim (s.semantic l)).trans_eq p.boundary.symm
  have t := s.technical l
  obtain ⟨v,cv,rv,ev⟩ := p.shared.occurs lim t.last.occurs
  exact ⟨⟨v,Fin.ext (cv.trans ey.symm),ev,p.shared.below nf.toOrdered nt.toOrdered lim
    t.last cv rv ev⟩,t.low⟩

theorem local_pack (g : D.Uses i a) (gm : D.Uses j m) (am : a < m) :
    ∃ f' X' Y', Bundle G (U K r) (Row.bump (s.gear i) 0) (localCol p a) f' X' Y' ∧
      Kept s p f' ∧ Kept s p X' ∧ Kept s p Y' ∧
      (∀ ⦃j b⦄, D.Uses j b → localCol p a < localCol p b → Y' < localCol p b) ∧
      Y'.val < front.length := by
  obtain ⟨f,X,Y,q⟩ := s.packet g
  have nf := build_normal_of_success ha
  have ym := q.before gm am
  have xm := (q.body.tag.lt nf.toOrdered).trans ym
  have fm := q.body.before.trans xm
  have ea := z.local_val (s.head g)
  have ef := z.local_val q.first
  have ex := z.local_val q.second
  have ey := z.local_val q.third
  refine ⟨localCol p f,localCol p X,localCol p Y,
    ⟨by rw [ea,ef,q.body.next],(z.local_lt q.first q.second).mpr q.body.before,
      z.left_path q.second q.body.left ea ex,z.left_path q.third q.body.right ea ey,
      z.left_path q.third q.body.tag ex ey⟩,
    ⟨f,q.first,.inr ⟨fm,ef⟩⟩,⟨X,q.second,.inr ⟨xm,ex⟩⟩,⟨Y,q.third,.inr ⟨ym,ey⟩⟩,
    ?_,ey.trans_lt (z.lim q.third)⟩
  exact fun {_ _} e l => (z.local_lt q.third (s.head e)).mpr
    (q.before e ((z.local_lt (s.head g) (s.head e)).mp l))

end Safe
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Safe.local_pack

