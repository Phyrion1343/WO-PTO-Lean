import OneYTruth.BareGap.Window
import OneYTruth.Gap.PacketExtract

/-! Two successors above a limit stage suffice for a mixed graph. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

open Levels (Through)
open PacketTower (Family)

structure Gate (H : HeadData V) (u b : U) : Prop where
  trans : Head.Trans V u
  closed : Levels.History.Closed V u
  height : Mem V H.height u
  carrier : Mem V H.carrier u
  next : ∃ a v t, Head.Trans V a ∧ Mem V u a ∧ Truth.RowTest V a v t ∧
    Levels.Def V (Truth.tests V) b a v t

namespace Gate
variable {u b : U} (G : Gate H u b)
include G

theorem safe (z : U) (l : Local.Safe H z) : Mem V z u := by
  cases l with
  | old h => exact G.trans _ G.carrier _ ((H.old _).mp h)
  | height => exact G.height
  | carrier => exact G.carrier
  | enlarged h =>
    obtain ⟨k,m,p⟩ := G.closed.add _ _ G.height G.height
    have e := Canonical.ext H k z fun y => (p y).trans (h y).symm
    exact e ▸ m

theorem space (A : Raw (Tests V)) (d : ℕ) (s : Addr H r) (x : Axis H) :
    ∃ z, Mem V z u ∧ Record d A z s x := by
  obtain ⟨i,l,p⟩ := G.closed.pair _ _
    (G.safe _ (.old (H.num_old (Sentence.num A s.band.val)))) (G.safe _ (.axis s.target))
  obtain ⟨j,m,q⟩ := G.closed.pair _ _ (G.safe _ (.axis (stamp d s))) (G.safe _ (.axis x))
  obtain ⟨z,t,e⟩ := G.closed.pair _ _ l m
  exact ⟨z,t,Quad.make e p q⟩

theorem build (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A) {s : Addr H r}
    (past : ∀ t, Live d t → t < s → Has d A u t) : Has d A b s := by
  obtain ⟨a,v,t,tr,m,row,step⟩ := G.next
  obtain ⟨g,l,w⟩ := Local.write_graph P D h d s _ _ _ _ _ tr
    (fun _ e => tr _ m _ (G.safe _ e)) m row step
  refine ⟨g,l,finish h past ?_ w⟩
  intro y _ _ x _
  obtain ⟨z,n,c⟩ := G.space A d y x
  exact ⟨_,tr _ m _ n,c⟩

end Gate

variable {c g z i j k : U} {L : U → U}

def Limit (V : ℕ → U → U → Prop) (i : U) :=
  ∀ x, Mem V x i → ∃ y, Mem V x y ∧ Mem V y i

theorem Limit.no (H : HeadData V) (o : Head.Ord V i) (lim : Limit V i) :
    ¬∃ u, Levels.Before V u i := by
  rintro ⟨u,h⟩
  obtain ⟨v,w,e⟩ := lim _ h.1
  rcases h.2 _ e with d|rfl
  · exact irreflexive H _ (o.2 _ e _ w _ d)
  exact irreflexive H _ w

theorem Limit.succ (H : HeadData V) (o : Head.Ord V i) (lim : Limit V i)
    {x} (l : Mem V x i) : ∃ y, Mem V y i ∧ Levels.Before V x y := by
  obtain ⟨y,r|rfl,q⟩ := PacketTower.succ H o l
  · exact ⟨y,r,q⟩
  exact (lim.no H o ⟨x,q⟩).elim

variable (F : Family V c g z L) (M : HeadData V)
include F M

theorem next_level (m : Through V c j) (p : Levels.Before V i j) :
    Levels.History.Step V (L i) (L j) :=
  (F.step M m p (F.trans M _ (.inl (m.down F.run.1 p.1)))).1

theorem closed (m : Through V c i) (high : Mem V M.height i) (lim : Limit V i) :
    Levels.History.Closed V (L i) := by
  have o := m.ord F.run.1
  have former {x : U} (l : Mem V x (L i)) :
      ∃ u, Mem V u i ∧ Mem V x (L u) := by
    obtain ⟨_,_,r⟩ := F.rows _ m
    have rule := (F.run.2.2.2.1 _ _ _ _ r).2.2.2.2.1
    obtain ⟨u,l,_,_,_,h,e⟩ := (rule ⟨fun q => q _ high,lim.no M o⟩ x).mp l
    exact ⟨u,l,F.unique h ▸ e⟩
  apply Levels.History.Room.closed M
  intro x y ex ey
  obtain ⟨u,f,b⟩ := former ex
  obtain ⟨v,h,d⟩ := former ey
  have low (v) (l : Mem V v i) : Through V c v := .inl (m.down F.run.1 l)
  have both : ∃ z, Mem V z i ∧ Mem V x (L z) ∧ Mem V y (L z) := by
    by_cases a : Mem V u v
    · exact ⟨v,h,F.nested M _ _ a (low _ h) _ b,d⟩
    by_cases l : Mem V v u
    · exact ⟨u,f,b,F.nested M _ _ l (low _ f) _ d⟩
    obtain rfl := HeadClock.compareIn M o f h a l
    exact ⟨u,f,b,d⟩
  obtain ⟨z,g,p,q⟩ := both
  obtain ⟨v,w,h⟩ := lim.succ M o g
  obtain ⟨r,a,t⟩ := lim.succ M o w
  exact ⟨_,_,_,p,q,next_level F M (low _ w) h,next_level F M (low _ a) t,
    F.nested M _ _ a m⟩

theorem gate (head : L M.height = M.carrier) (m : Through V c k)
    (p : Levels.Before V i j) (q : Levels.Before V j k) (high : Mem V M.height i) (lim : Limit V i) :
    Gate M (L i) (L k) := by
  have mj : Through V c j := .inl (m.down F.run.1 q.1)
  have mi : Through V c i := .inl (mj.down F.run.1 p.1)
  have ht := PacketTower.at_height M F head mi high
  refine ⟨F.trans M _ mi,closed F M mi high lim,ht,?_,?_⟩
  · obtain ⟨v,l,t⟩ := lim.succ M (mi.ord F.run.1) high
    have s := next_level F M (.inl (mi.down F.run.1 l)) t
    rw [head] at s
    exact F.nested M _ _ l mi _ (s.level M ((M.old _).mp M.shared))
  obtain ⟨v,t,row⟩ := F.rows _ mj
  obtain ⟨_,_,r⟩ := F.rows _ m
  exact ⟨_,_,_,F.trans M _ mj,(next_level F M mj p).level M ht,
    (F.run.2.2.2.1 _ _ _ _ row).2.2.1,(F.run.2.2.2.1 _ _ _ _ r).2.2.2.2.2 _ q _ _ _ row⟩

#print axioms Gate.build
#print axioms gate

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
