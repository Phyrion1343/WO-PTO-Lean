import OneYTruth.BareGap.Back
import OneYTruth.Gap.EarlyHead

/-! The open graph at the height of an old head is the union of
its internal constructibility histories. Its rows can be compared even
if the old ordinal order is externally ill-founded. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct Formula Function Levels HeadClock
variable {U : Type} {V : ℕ → U → U → Prop} {g i a v t : U}

def LogEntry {V : ℕ → U → U → Prop} (x : Old V) :=
  ∃ c k b, History.Runs (part V) c k b ∧ Mem (part V) x k

def Collect (V : ℕ → U → U → Prop) (P : Old V → Prop) (g : U) :=
  ∀ x, Mem V x g ↔ ∃ y : Old V, y.val = x ∧ P y

namespace Union
variable (H : HeadData V) (q : Collect V LogEntry g)

include H in
theorem take {c k b : Old V} (q : Collect V LogEntry g)
    (h : History.Runs (part V) c k b) (r : Levels.Row V k.val i a v t) : Levels.Row V g i a v t := by
  obtain ⟨x,m,p⟩ := r
  exact ⟨x,(q x).mpr ⟨⟨x,H.closed k.property m⟩,rfl,c,k,b,h,m⟩,p⟩

theorem source (q : Collect V LogEntry g) (r : Levels.Row V g i a v t) :
    ∃ c k b : Old V, History.Runs (part V) c k b ∧ Levels.Row V k.val i a v t := by
  obtain ⟨x,m,p⟩ := r
  obtain ⟨y,rfl,c,k,b,h,u⟩ := (q x).mp m
  exact ⟨c,k,b,h,y.val,u,p⟩

include H q
theorem same {c k b : Old V} (h : History.Runs (part V) c k b) (s : Through V c.val i) :
    History.Same V k.val g i := by
  intro a v t
  refine ⟨take H q h,fun r => ?_⟩
  obtain ⟨c',k',b',h',r'⟩ := source q r
  have d := HullCatalog.transfer H h'
  exact (History.coherent H (HullCatalog.transfer H h) d s
    (d.2.2.2.1 _ _ _ _ r').1 a v t).mpr r'

theorem strict (vl : Constructible Truth.checks (part V)) : Strict V H.height g H.carrier := by
  have old {i : U} {c : Old V} (h : Head.Ord (part V) c) (p : Through V c.val i) :
      Mem V i H.height := by
    have o := (H.height_iff _).mpr h
    exact p.elim (fun l => H.height_ord.1 _ o _ l) (fun e => e.symm ▸ o)
  refine ⟨H.height_ord,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨y,rfl,c,k,b,h,l⟩ := (q x).mp m
    obtain ⟨j,a,v,t,p,w⟩ := (HullCatalog.transfer H h).2.1 y.val l
    exact ⟨_,_,_,_,old h.1 p,w⟩
  · intro i l
    let j := asOrd H ⟨i,((H.ordinals _).mp l).1⟩ ((H.height_iff _).mp l)
    obtain ⟨a,v,t,c,k,b,h,r⟩ := early_exists H vl j
    exact ⟨a.val,v.val,t.val,take H q h ((HullCatalog.window H).record _ _ _ _ _ |>.mp r)⟩
  · intro i a v t r
    obtain ⟨c,k,b,h,s⟩ := source q r
    have d := HullCatalog.transfer H h
    have f := d.2.2.2.1 _ _ _ _ s
    exact History.check_move f (.inl (old h.1 f.1)) fun j m =>
      same H q h (f.1.trans d.1 m)
  intro x
  constructor
  · intro m
    obtain ⟨c,k,b,h,p⟩ := vl ⟨x,(H.old x).mpr m⟩
    rw [Truth.local_exact] at h
    obtain ⟨v,t,r⟩ := (HullCatalog.transfer H h).2.2.2.2
    exact ⟨_,_,_,_,take H q h r,p⟩
  rintro ⟨i,a,v,t,r,m⟩
  obtain ⟨c,k,b,h,s⟩ := source q r
  obtain ⟨y,my,p⟩ := s
  obtain ⟨j,z,w,u,_,p'⟩ := h.2.1 ⟨y,H.closed k.property my⟩ my
  have e := p.unique (show Triple V y j.val z.val w.val u.val from
    by exact ((HullCatalog.window H).triple _ _ _ _ _).mp p')
  rw [e.2.1] at m
  exact (H.old _).mp (H.closed z.property m)

#print axioms strict
end Union
end OmegaY.PTO.Gap.Thin.Bare
