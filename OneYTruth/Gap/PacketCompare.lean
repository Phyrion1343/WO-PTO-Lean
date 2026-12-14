import OneYTruth.Gap.PacketOrder

/-! Monotonicity of actual addition and multiplication certificates.
Different certificates are allowed to use unrelated isomorphism graphs. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d e f g i j l p q s t w x y z : U} {mul : Bool}

theorem zero (H : HeadData V) : ∃ z, Mem V z H.omega ∧ Index.Zero V z := H.least.1.1

theorem one (H : HeadData V) : ∃ z, Index.One V z := by
  obtain ⟨x,_,h⟩ := zero H
  obtain ⟨z,l⟩ := (HeadBackground.base H).double x x
  exact ⟨z,x,h,l⟩

theorem zero_eq (H : HeadData V) (s : Index.Zero V x) (t : Index.Zero V y) : x = y :=
  Canonical.ext H _ _ fun i => iff_of_false (s i) (t i)

theorem zero_in_one (H : HeadData V) (s : Index.Zero V x) (t : Index.One V y) : Mem V x y := by
  obtain ⟨v,h,u⟩ := t
  exact (u x).mpr (.inl (zero_eq H s h))

theorem one_eq (H : HeadData V) (s : Index.One V x) (t : Index.One V y) : x = y := by
  obtain ⟨v,h,u⟩ := s
  obtain ⟨w,m,n⟩ := t
  obtain rfl := zero_eq H h m
  exact Canonical.ext H _ _ fun i => (u i).trans (n i).symm

structure Chart (V : ℕ → U → U → Prop) (mul : Bool) (a b c : U) where
  graph : U
  clean : Index.Clean V mul a b c graph
  total : Index.Total V mul a b graph
  onto : Index.Onto V c graph
  cmp : Index.Compare V graph
  ord : Head.Ord V c

theorem chart (op : Index.Op V mul a b c) : Nonempty (Chart V mul a b c) := by
  obtain ⟨_,_,o,g,h,k,l,t⟩ := op
  exact ⟨⟨g,h,k,l,t,o⟩⟩

namespace Chart
variable {n : Bool} (A : Chart V mul a b c) (B : Chart V n d e f)

def transport (u v : U) := ∃ i j, Index.Row V A.graph i j u ∧ Index.Row V B.graph i j v

theorem defined (H : HeadData V) :
    Def V (up {id} id) (fun z : U × U => A.transport B z.1 z.2) := by
  obtain ⟨w,hw⟩ := parts H A.graph
  obtain ⟨t,ht⟩ := parts H w
  let i := (Term.snd (up ({id} : Set (U → U)) id) id).fst (id : U → U)
  let j := Term.snd (up (up ({id} : Set (U → U)) id) id) (id : U → U)
  have k := exists_mem (Term.const t) (exists_mem (Term.const t)
    ((row H A.graph i j (((ident.fst id).fst id).fst id)).and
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

include A B
theorem initial (H : HeadData V) (o : Head.Ord V w)
    (inside : ∀ i j, Index.Point V mul a b i j → Index.Point V n d e i j)
    (low : ∀ i j, Index.Point V mul a b i j → ∀ z, Index.Row V B.graph i j z → Mem V z w) :
    Below V c w := by
  apply emb H A.ord o (A.transport B) (A.defined B H)
  · intro u l
    obtain ⟨i,j,r⟩ := A.onto u l
    have k := (A.clean.typed r).1
    obtain ⟨v,h⟩ := B.total _ _ (inside _ _ k)
    exact ⟨v,low _ _ k _ h,i,j,r,h⟩
  · rintro u v m _ s t ⟨i,j,h,e⟩ ⟨p,q,g,f⟩
    exact (B.cmp _ _ _ e _ _ _ f).2.mpr ((A.cmp _ _ _ h _ _ _ g).2.mp m)

theorem le (H : HeadData V)
    (inside : ∀ i j, Index.Point V mul a b i j → Index.Point V n d e i j) :
    Below V c f :=
  A.initial B H B.ord inside fun _ _ _ _ m => (B.clean.typed m).2

theorem lt (H : HeadData V)
    (inside : ∀ i j, Index.Point V mul a b i j → Index.Point V n d e i j)
    (pt : Index.Point V n d e p q)
    (low : ∀ i j, Index.Point V mul a b i j → Index.Before V i j p q) :
    Mem V c f := by
  obtain ⟨w,h⟩ := B.total _ _ pt
  have mw := (B.clean.typed h).2
  have ow := PairLex.member_ord B.ord mw
  have sub := A.initial B H ow inside fun i j r x k =>
    (B.cmp _ _ _ k _ _ _ h).2.mpr (low _ _ r)
  exact sub.down H ow A.ord.1 B.ord mw

end Chart

theorem monotone (H : HeadData V) (u : Index.Op V mul a b c) (v : Index.Op V mul d e f)
    (l : Below V a d) (r : Below V b e) : Below V c f := by
  obtain ⟨A⟩ := chart u
  obtain ⟨B⟩ := chart v
  apply A.le B H
  cases mul
  · rintro i j (⟨h,m⟩|⟨h,m⟩)
    · exact .inl ⟨h,l _ m⟩
    · exact .inr ⟨h,r _ m⟩
  · exact fun _ _ h => ⟨r _ h.1,l _ h.2⟩

theorem mul_lt (H : HeadData V) (u : Index.Times V a b c) (v : Index.Times V d e f)
    (l : Below V a d) (n : Mem V i d) (r : Mem V b e) : Mem V c f := by
  obtain ⟨A⟩ := chart u
  obtain ⟨B⟩ := chart v
  exact A.lt B H (p:=b) (q:=i) (fun _ _ h => ⟨v.2.1.1 _ r _ h.1,l _ h.2⟩) ⟨r,n⟩
    (fun _ _ h => .inl h.1)

theorem plus_lt (H : HeadData V) (u : Index.Plus V a b c) (v : Index.Plus V a e f)
    (r : Mem V b e) : Mem V c f := by
  obtain ⟨A⟩ := chart u
  obtain ⟨B⟩ := chart v
  obtain ⟨p,hp⟩ := one H
  apply A.lt B H (p:=p) (q:=b) _ (.inr ⟨hp,r⟩)
  · rintro i j (⟨h,_⟩|⟨h,m⟩)
    · exact .inl (zero_in_one H h hp)
    · exact .inr ⟨one_eq H h hp,m⟩
  · rintro i j (⟨h,m⟩|⟨h,m⟩)
    · exact .inl ⟨h,m⟩
    · exact .inr ⟨h,v.2.1.1 _ r _ m⟩

#print axioms monotone
#print axioms mul_lt
#print axioms plus_lt
end OmegaY.PTO.Gap.Thin.PacketTower
