import OneYTruth.BareGap.Block
import OneYTruth.Gap.PacketNatural

/-! Each digit q uses the limit at (q,ω) in the local ω²-product.
There is a further limit before the cutoff even for the last digit. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open Reduct PacketTower BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {c i j k u z t w q q' D y : U} {n m : ℕ}

theorem omega_square (H : HeadData V) (h : Index.Times V H.omega H.omega D) :
    Mem V H.omega D := by
  obtain ⟨A⟩ := PacketTower.chart h
  obtain ⟨a,l,_⟩ := PacketTower.zero H
  obtain ⟨b,m,p⟩ := omega_open H _ l
  obtain ⟨v,r⟩ := A.total b a ⟨p,l⟩
  have mv := (A.clean.typed r).2
  have ov := PairLex.member_ord A.ord mv
  have sub := column H A h.1 (i := a) (fun _ s => ⟨l,s⟩) ov
    (fun _ _ _ f => (A.cmp _ _ _ f _ _ _ r).2.mpr (.inl m))
  exact sub.down H ov h.1.1 A.ord mv

theorem prod_limit (H : HeadData V) (C : PacketTower.Chart V true D u y)
    (o : Head.Ord V D) (mw : Mem V H.omega D) (e : Index.Row V C.graph q H.omega j) :
    Limit V j ∧ ∃ z, Mem V z j := by
  obtain ⟨a,l,_⟩ := PacketTower.zero H
  have mq := (C.clean.typed e).1.1
  obtain ⟨b,h⟩ := C.total q a ⟨mq,o.1 _ mw _ l⟩
  refine ⟨?_,b,(C.cmp _ _ _ h _ _ _ e).2.mpr (.inr ⟨rfl,l⟩)⟩
  intro x m
  obtain ⟨i,k,r⟩ := C.onto _ (C.ord.1 _ (C.clean.typed e).2 _ m)
  rcases (C.cmp _ _ _ r _ _ _ e).2.mp m with p|⟨rfl,p⟩
  · exact ⟨b,(C.cmp _ _ _ r _ _ _ h).2.mpr (.inl p),
      (C.cmp _ _ _ h _ _ _ e).2.mpr (.inr ⟨rfl,l⟩)⟩
  obtain ⟨v,p,t⟩ := omega_open H _ p
  obtain ⟨z,d⟩ := C.total _ _ ⟨mq,o.1 _ mw _ t⟩
  exact ⟨z,(C.cmp _ _ _ r _ _ _ d).2.mpr (.inr ⟨rfl,p⟩),
    (C.cmp _ _ _ d _ _ _ e).2.mpr (.inr ⟨rfl,t⟩)⟩

structure Plan (H : HeadData V) (n : ℕ) (q c : U) where
  R : U
  l : U
  D : U
  u : U
  y : U
  number : Check.NatAt V (n+1) R
  square : Index.Times V H.omega H.omega D
  pred : Check.Succ V q u
  size : Index.Times V D u y
  low : Mem V y l
  cap : Mem V l H.height
  tail : PacketTower.Chart V true D u y
  full : Block H R l c

theorem plan (h : Clock V H.height H.omega (n+1) q c) : Nonempty (Plan H n q c) := by
  obtain ⟨R,D,u,y,s,l,r,a,p,b,w,e,cap,t⟩ := h
  obtain ⟨T⟩ := PacketTower.chart b
  obtain ⟨B⟩ := Block.ofPrefix t
  exact ⟨⟨R,l,D,u,y,r,a,p,b,(e _).mpr (.inl ((w _).mpr (.inr rfl))),cap,T,B⟩⟩

namespace Plan
variable (S : Plan H n q c)

def Tick (x i : U) :=
  ∃ j, Mem V j S.y ∧ Index.Row V S.tail.graph x H.omega j ∧ Index.Row V S.full.graph S.R j i

theorem small {x i : X → U} (a : Term Γ x) (b : Term Γ i) :
    Def V Γ (fun w => S.Tick (x w) (i w)) :=
  exists_mem (Term.const S.y) ((PacketTower.row H S.tail.graph (a.fst id)
    (Term.const _) (Term.snd _ _)).and
      (PacketTower.row H S.full.graph (Term.const _) (Term.snd _ _) (b.fst id)))

theorem total (l : Mem V t q ∨ t = q) : ∃ i, S.Tick t i := by
  obtain ⟨j,r⟩ := S.tail.total t H.omega ⟨(S.pred _).mpr l,omega_square H S.square⟩
  have m := (S.tail.clean.typed r).2
  have p := H.height_ord.2 _ S.cap _ S.low _ m
  obtain ⟨i,b⟩ := S.full.total S.R j ⟨H.height_ord.1 _ S.cap _ p,.inr ⟨rfl,p⟩⟩
  exact ⟨i,j,m,r,b⟩

theorem inc (a : S.Tick t i) (b : S.Tick w j) (l : Mem V t w) : Mem V i j := by
  obtain ⟨_,_,r,u⟩ := a
  obtain ⟨_,_,f,v⟩ := b
  exact (S.full.cmp _ _ _ u _ _ _ v).2.mpr (.inr ⟨rfl,(S.tail.cmp _ _ _ r _ _ _ f).2.mpr (.inl l)⟩)

theorem lim (a : S.Tick t i) : Limit V i ∧ Mem V H.height i ∧ Mem V i c := by
  obtain ⟨_,_,f,v⟩ := a
  obtain ⟨l,_,p⟩ := prod_limit H S.tail S.size.1 (omega_square H S.square) f
  obtain ⟨u,h,_⟩ := Check.in_omega H 0
  exact ⟨S.full.limit v S.cap p l,S.full.whole (HeadClock.num_mem H h S.number (by omega)) v S.cap p,
    (S.full.typed v).2⟩

theorem prev (a : S.Tick t i) (lt : m < n)
    (h : Clock V H.height H.omega (m+1) q' z) : Mem V z i := by
  obtain ⟨_,_,f,v⟩ := a
  obtain ⟨_,_,p⟩ := prod_limit H S.tail S.size.1 (omega_square H S.square) f
  obtain ⟨T⟩ := plan h
  have o := PairLex.member_ord (omega_ord H) (PacketTower.numeral H S.number)
  exact S.full.prev T.full o (HeadClock.num_mem H T.number S.number (by omega)) v S.cap p

theorem room (a : S.Tick t i) :
    ∃ j k, Mem V j c ∧ Levels.Before V i j ∧ Mem V k c ∧ Levels.Before V j k := by
  obtain ⟨v,m,h,r⟩ := a
  obtain ⟨w,p⟩ := S.full.total S.R S.y
    ⟨H.height_ord.1 _ S.cap _ S.low,.inr ⟨rfl,S.low⟩⟩
  have mw := (S.full.typed p).2
  have ow := PairLex.member_ord S.full.ord mw
  have l := S.full.limit p S.cap m (prod_open S.size (prod_open S.square (omega_open H)))
  obtain ⟨j,a,b⟩ := Limit.succ H ow l ((S.full.cmp _ _ _ r _ _ _ p).2.mpr (.inr ⟨rfl,m⟩))
  obtain ⟨k,d,e⟩ := Limit.succ H ow l a
  exact ⟨_,_,S.full.ord.1 _ mw _ a,b,S.full.ord.1 _ mw _ d,e⟩

end Plan
#print axioms Plan.room
#print axioms Plan.prev

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
