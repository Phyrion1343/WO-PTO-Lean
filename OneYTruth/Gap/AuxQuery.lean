import OneYTruth.Gap.AuxScript

/-! Quantification over pointed sets and lookup of old records. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Script
open SetTree (Obj Point elem Edge Link Diagram Bisim Same)
variable {B : Frame K 2 (m+1) N R O} {A : SetTree.Arithmetic B.test B.sets}
  {v : Val N R O}


def setAt (x : ℕ) (p : F K 2 (m+1)) : F K 2 (m+1) :=
  F.ex .set x (F.ex .num x (((closed : F K 2 (m+1)).rename
    ⟨id,fun _ => x,id⟩).both p))

def bind (v : Val N R O) (i : ℕ) (n : N) (r : R) : Val N R O :=
  { v with num := update v.num i n, real := update v.real i r }

theorem setAt_iff (A : SetTree.Arithmetic B.test B.sets) (x : ℕ) (p : F K 2 (m+1)) :
    B.holds v (setAt x p) ↔ ∃ (q : Point A) (r : R), Ranking.names B q.graph.rel r ∧
      B.holds (bind v x q.root r) p := by
  simp only [setAt,F.ex_set,F.ex_num,F.holds_both,F.rename_spec,closed_iff A,
    graph,Val.subst,comp_apply,update_self]
  constructor
  · rintro ⟨r,n,t,l⟩
    exact ⟨⟨⟨asReal B r,t⟩,n⟩,r,rfl,l⟩
  rintro ⟨q,r,t,l⟩
  refine ⟨r,q.root,?_,l⟩
  have e : asReal B r = q.graph.rel := Subtype.ext t
  rw [e]
  exact q.graph.ind

def query : F K 2 (m+1) :=
  setAt 1 (equal.both (.atom (.call 1 (keys K) (Ranking.args 1 1 (K+1)))))

theorem query_iff {q : Point A} (t : represents B v 0 q) :
    B.holds v query ↔ Joint.row B (v.ord (K+1)) (toLex (v.ord ∘ keys K)) (elem q) := by
  rw [query,setAt_iff A]
  have f (p : Point A) (r : R) (h : Ranking.names B p.graph.rel r) :
      B.holds (bind v 1 p.root r) equal ↔ elem q = elem p := by
    apply equal_iff
    · simpa [represents,bind] using t
    simp [represents,bind,h]
  have call (p : Point A) (r : R) :
      B.holds (bind v 1 p.root r) (.atom (.call 1 (keys K) (Ranking.args 1 1 (K+1)))) ↔
        B.rel 1 (v.ord ∘ keys K) ⟨fun _ => p.root,fun _ => r,fun _ => v.ord (K+1)⟩ := by
    simp [Frame.holds,Frame.atom,Val.arg,bind,Ranking.args,comp_def]
  constructor
  · rintro ⟨p,r,l,b⟩
    rw [F.holds_both,f p r l,call] at b
    exact ⟨_,⟨p,b.1.symm,rfl,rfl,rfl,l⟩,b.2⟩
  rintro ⟨⟨n,w,o⟩,⟨p,e,l,u,j,s⟩,a⟩
  refine ⟨p,w 0,s,?_⟩
  rw [F.holds_both,f p _ s,call]
  refine ⟨e.symm,?_⟩
  change n = _ at l
  change w = (fun _ => w 0) at u
  change o = _ at j
  change B.rel 1 (v.ord ∘ keys K) ⟨n,w,o⟩ at a
  rw [l,u,j] at a
  exact a

def rank : F K 2 (m+1) :=
  (Ranking.pred 0 0 1 0).both (.all .ord 2
    (.imp (Ranking.pred 0 0 1 2) (F.atom (.below 2 0)).neg))

theorem rank_iff [LinearOrder O] {p : F K 2 (m+1)} (h : Good B (Joint.signature p))
    (t : Keys K O) {q : Point A} (w : represents B v 0 q) :
    (B.mask 1 t).holds v rank ↔ Ranking.rank h rfl (v.ord 1) (elem q) = v.ord 0 := by
  rw [Ranking.rank_iff h rfl w.1]
  simp only [rank,F.holds_both,Ranking.read_pred,Frame.holds,F.holds_neg,Frame.atom,
    Ranking.reach,Frame.mask,update_self,update_of_ne (by decide : (1:ℕ) ≠ 2),
    update_of_ne (by decide : (0:ℕ) ≠ 2),if_neg (by decide : (0 : Fin 2) ≠ 1),h.lt,not_lt,w.2]

#print axioms setAt_iff
#print axioms query_iff
#print axioms rank_iff
end Script
end OmegaY.PTO.Gap.Aux
