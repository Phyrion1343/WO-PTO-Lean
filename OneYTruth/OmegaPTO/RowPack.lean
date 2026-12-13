import OneYTruth.OmegaPTO.RowKept

/-! Availability of old private packages at a transported cut.
A live private follower is separated from every other active head,
and neither a semantic cut nor the left field X can split a package. -/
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

structure Packet (s : Tracks D t x) (i : Nat) (a f X Y : Fin (Frame.ofMountain A).width) :
    Prop where
  used : D.Uses i a
  body : Bundle (Frame.ofMountain A) (U K r) (Row.bump (s.gear i) 0) a f X Y
  first : s.field f
  second : s.field X
  third : s.field Y
  before : ∀ ⦃j b⦄, D.Uses j b → a < b → Y < b

theorem packet (s : Tracks D t x) (g : D.Uses i a) : ∃ f X Y, s.Packet i a f X Y := by
  obtain ⟨f,X,Y,b,l,r,e,q⟩ := s.pack g
  exact ⟨_,_,_,g,b,l,r,e,q⟩

theorem intact_head (s : Tracks D t x) (nf : (F).Normal) (g : D.Uses i c) (e : D.Uses j b) :
    b.val + 1 ≠ c.val := by
  intro eq
  obtain ⟨f,X,Y,p⟩ := s.packet e
  have l := p.body.next.trans eq
  have a := p.body.before
  have q := p.before g (show b.val < c.val by omega)
  have xy : X < Y := by
    exact p.body.tag.lt nf.toOrdered
  omega

namespace Packet
variable (q : s.Packet i a f X Y)
include q

theorem left : a < f := by
  have e := q.body.next
  omega

theorem beforeX : a < X := lt_trans q.left q.body.before

theorem after (nf : (F).Normal) (g : D.Uses j b) (l : b < X) : b ≤ a := by
  by_contra! lt
  have lb := q.before g lt
  have xy := q.body.tag.lt nf.toOrdered
  exact (lt_irrefl _) (lt_trans (lt_trans lb l) xy)

theorem intact_X (nf : (F).Normal) (g : D.Uses j b) : b.val + 1 ≠ X.val := by
  intro e
  have ba := q.after nf g (show b.val < X.val by omega)
  have af := q.left
  have fx := q.body.before
  omega

theorem price : PTO.Path F (Row.bump (s.gear i) 0) (D.C i) X :=
  s.full q.used.1 q.second (lt_of_le_of_lt (s.head_lower q.used) q.beforeX)

theorem push (z : Safe s p) :
    Bundle G (U K r) (Row.bump (h (D.C i) (s.gear i)) 0) (R a) (R f) (R X) (R Y) :=
  p.right_bundle q.body (s.technical q.used.1) q.price (z.lim q.third)
    (fun e => z.intact q.used (q.body.next.symm.trans (congrArg Fin.val e))) z.high

end Packet

namespace Safe

variable (z : Safe s p)
include z

theorem fits : D.FitsIn front.length := s.bound (build_normal_of_success ha) z.tail

theorem hr (g : D.Uses i a) (e : D.Uses j b) (l : R a < R b) : a < b :=
  (z.right_lt (s.head g) (s.head e)).mp l

theorem right_pack (g : D.Uses i a) :
    ∃ f' X' Y', Bundle G (U K r) (Row.bump (h (D.C i) (s.gear i)) 0) (R a) f' X' Y' ∧
      Kept s p f' ∧ Kept s p X' ∧ Kept s p Y' ∧
      (∀ ⦃j b⦄, D.Uses j b → R a < R b → Y' < R b) ∧
      (∀ ⦃j b⦄, D.Uses j b → a < b → b ≤ c → Y'.val < b.val) := by
  obtain ⟨f,X,Y,q⟩ := s.packet g
  refine ⟨_,_,_,q.push z,⟨_,q.first,.inl rfl⟩,⟨_,q.second,.inl rfl⟩,
    ⟨_,q.third,.inl rfl⟩,?_,?_⟩
  · exact fun {_ _} u l => p.right_mono (q.before u (z.hr g u l)) (z.lim (s.head u))
  · intro j b u l bc
    have lt := q.before u l
    rw [z.early (lt_of_lt_of_le lt bc)]
    exact lt

theorem old_only {E : Ledger G r n M} (disc : E.Disciplined)
    (col : ∀ i, i < n → E.C i = R (D.C i))
    (used : ∀ ⦃i b⦄, E.Uses i b → ∃ a, D.Uses i a ∧ b = R a) :
    ∃ s' : Tracks E (R t) x, s'.field = Kept s p ∧
      ∀ i, s'.gear i = h (D.C i) (s.gear i) := by
  refine ⟨⟨s.positive,disc,s.mark,Kept s p,(fun i => h (D.C i) (s.gear i)),?_,fun {_} => z.short,fun {_ _} => z.pair,
    ?_,fun {_} => z.sent,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro i l; rw [col i l]; exact z.technical l
  · intro i a l g; rw [col i l]; exact z.full l g
  · intro i l; rw [col i (l.trans_lt s.mark)]; exact z.marked l
  · intro i a u; obtain ⟨b,g,rfl⟩ := used u
    exact ⟨_,s.head g,.inl rfl⟩
  · intro i a u; obtain ⟨b,g,rfl⟩ := used u
    obtain ⟨_,_,_,q,hf,hx,hy,v,_⟩ := z.right_pack g
    refine ⟨_,_,_,q,hf,hx,hy,?_⟩
    intro j a h'
    obtain ⟨d,w,rfl⟩ := used h'
    exact v w

end Safe
end OmegaY.PTO.Table.Ledger.Tracks
#print axioms OmegaY.PTO.Table.Ledger.Tracks.Safe.old_only

