import OneYTruth.OmegaPTO.TableRound
import OneYTruth.OmegaPTO.RowIssue

/-! The first two cuts preserve the old private package and install
one, then two, technical points before it. All prices at the earlier
semantic labels remain frozen. -/
namespace OmegaY.PTO.Table.Ledger.Tracks
open Geometry Geometry.Frame Canonical Expansion Public
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

variable {K r n k c u x i m : Nat} {M : Table K} {H : Word K} {j : Fin K}
  {front : List Nat} {last : Nat} {A B : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D : Ledger (Frame.ofMountain A) r n M}
  {t T f X Y a b : Fin (Frame.ofMountain A).width}
  {s : Tracks D t x}
local notation "F" => Frame.ofMountain A
local notation "T₀" => D.T k j (Word.head j H) c
local notation "P" => H j - 1
local notation "α" => Row.bump (s.gear (H j)) 0
local notation "β" => Row.bump (s.gear (P)) 0

theorem advance_pair (pay : Payment r n M c u k H) (q : D.Foreign k c H j)
    (p : s.Packet (H j) (T₀) f X Y) (st : s.Progress m (P) (T₀) f X) (lt : m < 2)
    (step : RowStep v ha (α) X Y)
    (tail : t.val < front.length) (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K) :
    ∃ (E : Ledger (Frame.ofMountain step.B) r n M) (z : Tracks E (step.rightCol t) x),
      z.Round k c H j (m+1) := by
  have nf := build_normal_of_success ha
  have in' := p.used.1
  have earlier : P < H j := by have := q.last.1.1; omega
  have pn := earlier.trans in'
  have cp := q.label_lt pay s.disc.toClean
  have ax := (s.head_lower p.used).trans_lt p.beforeX
  have px := cp.trans p.beforeX
  have safe : Safe s step :=
    ⟨tail,p.second,p.third,s.price_high nf in',
      (high_finite s.positive r (finite_next (s.technical in').low)).le,
      ⟨_,rfl⟩,fun {_ _} g => p.intact_X nf g⟩
  obtain ⟨E,disc,col,head,act,used⟩ := relocate step s.disc safe.fits ev dim
  obtain ⟨z,fields,gear⟩ := safe.old_only disc (fun _ _ => col _) used
  have old : E.Foreign k c H j := ⟨q.last,by rw [act]; exact q.absent,q.foreign⟩
  refine ⟨E,z,old,step.rightCol f,step.rightCol X,step.rightCol Y,?_⟩
  rw [head]
  have field {a} (e : s.field a) : z.field (step.rightCol a) := by
    rw [fields]; exact ⟨a,e,.inl rfl⟩
  constructor
  · refine ⟨?_,?_,field p.first,field p.second,field p.third,?_⟩
    · refine ⟨in',.inr ⟨k,j,_,c,pay.kr,E.ticket pay.kr (pay.prefix_ticket j),
        Word.head_early _ le_rfl,head _ _ _ _⟩⟩
    · rw [gear]
      exact p.push safe
    · intro l b hb tl
      obtain ⟨a,g,rfl⟩ := used hb
      exact step.right_mono (p.before g (safe.hr p.used g tl)) (safe.lim (s.head g))
  have g := gear (P)
  rw [step.fixed px (s.technical pn).last.occurs] at g
  have ef := safe.early p.body.before
  have et := safe.early p.beforeX
  have xy := p.body.tag.lt nf.toOrdered
  rcases st with rfl|⟨rfl,a,fa,l,h,b⟩|⟨rfl,_⟩
  · have pp := s.full pn (s.semantic in') (D.pos earlier in')
    have lt' := (s.technical pn).strict (s.technical in') nf pp
    have ready := ((s.full pn p.second px).ready nf).2
    obtain ⟨t',a,eq,ea,l,h,b⟩ := p.body.first step lt' ready
    rw [show t' = step.rightCol (T₀) from Fin.ext (eq.trans et.symm)] at l h
    refine .inr (.inl ⟨rfl,a,?_,?_,l,?_⟩)
    · rw [fields]; exact ⟨X,p.second,.inr ⟨xy,ea⟩⟩
    · rw [Fin.lt_def,ef,ea]; exact p.body.before
    · rw [g,step.mapped_cut]; exact b
  · have aX := b.lt nf.toOrdered
    obtain ⟨w,y,ea,ey,tag⟩ := step.frozen b (safe.lim p.second)
    have left := safe.left_path fa h et ea
    have right := safe.left_path p.second p.body.left et ey
    refine .inr (.inr ⟨rfl,w,y,?_,?_,?_,?_⟩)
    · rw [fields]; exact ⟨a,fa,.inr ⟨aX.trans xy,ea⟩⟩
    · rw [fields]; exact ⟨X,p.second,.inr ⟨xy,ey⟩⟩
    · rw [Fin.lt_def,step.mapped_cut,ey,step.boundary]
      exact step.cut_lt
    · rw [g]
      exact ⟨by rw [ef,et,p.body.next],by rw [Fin.lt_def,ef,ea]; exact l,left,right,tag⟩
  · omega

theorem advance_last (pay : Payment r n M c u k H) (q : D.Foreign k c H j)
    (p : s.Packet (H j) (T₀) f X Y) (st : s.Progress 2 (P) (T₀) f X)
    (step : RowStep v ha (U K r) (T₀) X)
    (tail : t.val < front.length) (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K) :
    ∃ (E : Ledger (Frame.ofMountain step.B) r n M) (_ : Tracks E (step.rightCol t) x),
      E.Prepared k c u H := by
  have nf := build_normal_of_success ha
  have cp := q.label_lt pay s.disc.toClean
  have safe : Safe s step :=
    ⟨tail,s.head p.used,p.second,
      high_finite s.positive r (finite_next (finite_next finite_base)),
      le_rfl,⟨_,rfl⟩,fun {_ _} g => s.intact_head nf p.used g⟩
  obtain ⟨E,disc,prepared,col,used⟩ :=
    Ledger.third pay q step s.disc safe.fits ev dim p.body (U_band s.positive r)
  rcases st with z|⟨o,_⟩|⟨_,a,b,fa,fb,l,g⟩
  · omega
  · omega
  obtain ⟨z⟩ := safe.issue p.used cp g p.first fa fb l disc col used
  exact ⟨E,z,prepared⟩

end
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.advance_pair
#print axioms OmegaY.PTO.Table.Ledger.Tracks.advance_last

