import OneYTruth.BareGap.Gate
import OneYTruth.BareGap.Restriction

/-! Work with the very chart named by a local clock. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open Reduct PacketTower BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {R S c e l a b x y i j k u z t : U}

structure Block (H : HeadData V) (R l c : U) where
  graph : U
  ord : Head.Ord V c
  clean : ∀ p, Mem V p graph → ∃ i j r, Address V H.height R l i j ∧
    Mem V r c ∧ Index.Triple V p i j r
  total : ∀ i j, Address V H.height R l i j → ∃ r, Index.Row V graph i j r
  onto : Index.Onto V c graph
  cmp : Index.Compare V graph

theorem Block.ofPrefix (p : Prefix V H.height R l c) : Nonempty (Block H R l c) := by
  obtain ⟨o,g,d,t,v,h⟩ := p
  exact ⟨⟨g,o,d,t,v,h⟩⟩

variable (B : Block H R l c)

theorem Block.typed (w : Index.Row V B.graph i j x) :
    Address V H.height R l i j ∧ Mem V x c := by
  obtain ⟨p,h,b⟩ := w
  obtain ⟨_,_,_,v,m,d⟩ := B.clean p h
  obtain ⟨rfl,rfl,rfl⟩ := b.injective d
  exact ⟨v,m⟩

theorem Block.lower (w : Index.Row V B.graph R j x) (ml : Mem V l H.height)
    (p : Mem V z j) : ∃ y, Mem V y x ∧ Index.Row V B.graph R z y := by
  have a := (B.typed w).1
  have mj := (a.2.resolve_left (irreflexive H _)).2
  obtain ⟨y,h⟩ := B.total _ _ ⟨H.height_ord.1 _ a.1 _ p,
    .inr ⟨rfl,H.height_ord.2 _ ml _ mj _ p⟩⟩
  exact ⟨y,(B.cmp _ _ _ h _ _ _ w).2.mpr (.inr ⟨rfl,p⟩),h⟩

theorem Block.whole (h : Mem V i R) (w : Index.Row V B.graph R j x)
    (ml : Mem V l H.height) (p : Mem V z j) : Mem V H.height x := by
  obtain ⟨y,my,f⟩ := B.lower w ml p
  have oy := PairLex.member_ord B.ord (B.typed f).2
  have ox := PairLex.member_ord B.ord (B.typed w).2
  have sub : PacketTower.Below V H.height y := by
    apply emb H H.height_ord oy (Index.Row V B.graph i)
      (PacketTower.row H B.graph (Term.const i) (ident.fst id) (Term.snd _ _))
    · intro t m
      obtain ⟨v,q⟩ := B.total i t ⟨m,.inl h⟩
      exact ⟨v,(B.cmp _ _ _ q _ _ _ f).2.mpr (.inl h),q⟩
    exact fun _ _ l _ _ _ u v => (B.cmp _ _ _ u _ _ _ v).2.mpr (.inr ⟨rfl,l⟩)
  exact sub.down H oy H.height_ord.1 ox my

theorem Block.limit (w : Index.Row V B.graph R j x) (ml : Mem V l H.height)
    (p : Mem V z j) (lim : Limit V j) : Limit V x := by
  intro t m
  obtain ⟨i,k,q⟩ := B.onto t (B.ord.1 _ (B.typed w).2 _ m)
  have e : ∃ u, Mem V u j ∧ Index.Before V i k R u := by
    rcases (B.cmp _ _ _ q _ _ _ w).2.mp m with h|⟨rfl,h⟩
    · exact ⟨z,p,.inl h⟩
    obtain ⟨u,h,v⟩ := lim _ h
    exact ⟨u,v,.inr ⟨rfl,h⟩⟩
  obtain ⟨u,v,n⟩ := e
  obtain ⟨y,l,f⟩ := B.lower w ml v
  exact ⟨_,(B.cmp _ _ _ q _ _ _ f).2.mpr n,l⟩

def Block.join (C : Block H S b e) (v y : U) :=
  ∃ i j, Index.Row V C.graph i j v ∧ Index.Row V B.graph i j y

theorem Block.defined (C : Block H S b e) :
    Def V (up {id} id) (fun z : U × U => B.join C z.1 z.2) := by
  obtain ⟨w,hw⟩ := parts H C.graph
  obtain ⟨t,ht⟩ := parts H w
  let i := (Term.snd (up ({id} : Set (U → U)) id) id).fst (id : U → U)
  let j := Term.snd (up (up ({id} : Set (U → U)) id) id) (id : U → U)
  have k := exists_mem (Term.const t) (exists_mem (Term.const t)
    ((row H C.graph i j (((ident.fst id).fst id).fst id)).and
      (row H B.graph i j (((Term.snd {id} id).fst id).fst id))))
  apply k.congr
  intro x
  constructor
  · rintro ⟨i,_,j,_,l⟩
    exact ⟨i,j,l⟩
  · rintro ⟨i,j,h,m⟩
    obtain ⟨p,g,t,f,r⟩ := h
    obtain ⟨mi,mj⟩ := ht _ (hw _ g _ _ r).1 _ _ f
    exact ⟨i,mi,j,mj,⟨p,g,t,f,r⟩,m⟩

theorem Block.prev (C : Block H S b e) (o : Head.Ord V R) (r : Mem V S R)
    (w : Index.Row V B.graph R j x) (ml : Mem V l H.height) (p : Mem V z j) : Mem V e x := by
  obtain ⟨y,my,f⟩ := B.lower w ml p
  have oy := PairLex.member_ord B.ord (B.typed f).2
  have ox := PairLex.member_ord B.ord (B.typed w).2
  have sub : PacketTower.Below V e y := by
    apply emb H C.ord oy (B.join C) (B.defined C)
    · intro u m
      obtain ⟨i,k,v⟩ := C.onto _ m
      obtain ⟨k₀,n⟩ := (C.typed v).1
      have h : Mem V i R := n.elim (o.1 _ r _) (fun l => l.1.symm ▸ r)
      obtain ⟨q,l⟩ := B.total i k ⟨k₀,.inl h⟩
      exact ⟨q,(B.cmp _ _ _ l _ _ _ f).2.mpr (.inl h),i,k,v,l⟩
    rintro u v m _ s t ⟨i,j,h,d⟩ ⟨p,q,g,f⟩
    exact (B.cmp _ _ _ d _ _ _ f).2.mpr ((C.cmp _ _ _ h _ _ _ g).2.mp m)
  exact sub.down H oy C.ord.1 ox my

#print axioms Block.prev

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
