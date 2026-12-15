import OneYTruth.BareGap.Reach
import OneYTruth.Gap.ScriptReads

/-! Pointed graph codes independent of the number of history blocks. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

def edge (X i j : ℕ) : F 0 (r+1) 3 := Ranking.edge X i j

def closed : F 0 (r+1) 3 :=
  .all .set 1 (.imp
    (.all .num 0 (.imp
      (.all .num 1 (.imp (edge 0 1 0) (.atom (.mem 1 1))))
      (.atom (.mem 0 1))))
    (.all .num 0 (.atom (.mem 0 1))))

def graph (A : SetTree.Arithmetic B.test B.sets) (v : Val N R O) (x : ℕ) :=
  Induct B.sets (Edge A (asReal B (v.real x)))

def represents (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (v : Val N R O) (x : ℕ) (q : Point A) :=
  Ranking.names B q.graph.rel (v.real x) ∧ q.root = v.num x

theorem closed_iff (A : SetTree.Arithmetic B.test B.sets) (v : Val N R O) :
    B.holds v closed ↔ graph (B:=B) A v 0 := by
  simp only [closed,Frame.holds,edge,Ranking.read_edge A.raw,Frame.atom,update_self,
    update_of_ne (by decide : (0:ℕ) ≠ 1)]
  constructor
  · rintro h _ ⟨r,rfl⟩
    exact h r
  exact fun h r => h _ (B.admits r)

def matchPair : F 0 (r+1) 3 :=
  (.all .num 4 (.imp (edge 0 4 2)
    (F.ex .num 5 ((edge 1 5 3).both (edge 2 4 5)))) : F 0 (r+1) 3).both
  (.all .num 5 (.imp (edge 1 5 3)
    (F.ex .num 4 ((edge 0 4 2).both (edge 2 4 5)))))

def equal : F 0 (r+1) 3 :=
  F.ex .set 2 ((.all .num 2 (.all .num 3 (.imp (edge 2 2 3) matchPair)) : F 0 (r+1) 3).both
    (edge 2 0 1))

theorem equal_iff {p q : Point A} (l : represents B v 0 p) (r : represents B v 1 q) :
    B.holds v equal ↔ elem p = elem q := by
  rw [SetTree.elem_eq]
  have lp (i j) : B.mem (A.raw.pair i j) (v.real 0) ↔ Link p.graph i j :=
    Ranking.named l.1 _
  have rq (i j) : B.mem (A.raw.pair i j) (v.real 1) ↔ Link q.graph i j :=
    Ranking.named r.1 _
  have f : B.holds v equal ↔ ∃ c : R,
      Bisim p.graph q.graph (Edge A (asReal B c)) ∧
        Edge A (asReal B c) p.root q.root := by
    simp (disch := decide) only [equal,matchPair,F.ex_set,F.ex_num,F.holds_both,Frame.holds,
      edge,Ranking.read_edge A.raw,update_self,update_of_ne,lp,rq,l.2,r.2]
    rfl
  unfold Same
  rw [(asReal_surj B).exists]
  exact f

def belong : F 0 (r+1) 3 :=
  F.ex .num 2 ((edge 1 2 1).both
    ((equal : F 0 (r+1) 3).rename ⟨fun i => if i = 1 then 2 else i,id,id⟩))

theorem belong_iff {p q : Point A} (l : represents B v 0 p) (r : represents B v 1 q) :
    B.holds v belong ↔ SetTree.mem (elem p) (elem q) := by
  rw [SetTree.mem_elem,belong,F.ex_num]
  refine exists_congr fun i => ?_
  rw [F.holds_both,edge,Ranking.read_edge A.raw,F.rename_spec]
  refine and_congr ?_ (Iff.trans (equal_iff (p:=p) (q:=SetTree.child q i)
    ⟨l.1,?_⟩ ⟨r.1,?_⟩) eq_comm)
  · simpa [r.2,Link,Edge] using (Ranking.named r.1 (A.raw.pair i q.root))
  · simpa [Val.subst] using l.2
  simp [Val.subst,SetTree.child]

def setAt (x : ℕ) (p : F 0 (r+1) 3) : F 0 (r+1) 3 :=
  F.ex .set x (F.ex .num x (((closed : F 0 (r+1) 3).rename
    ⟨id,fun _ => x,id⟩).both p))

def bind (v : Val N R O) (i : ℕ) (n : N) (r : R) : Val N R O :=
  { v with num := update v.num i n, real := update v.real i r }

theorem setAt_iff (A : SetTree.Arithmetic B.test B.sets) (x : ℕ) (p : F 0 (r+1) 3) :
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

def corr (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (v : Val N R O) (σ : ℕ → Obj A) :=
  ∀ j, ∃ q : Point A, represents B v j q ∧ elem q = σ j

theorem corr.more {σ : ℕ → Obj A} (l : corr B v σ) (x : ℕ) (q : Point A) (r : R)
    (g : Ranking.names B q.graph.rel r) :
    corr B (bind v x q.root r) (update σ x (elem q)) := by
  intro j
  by_cases e : j = x
  · subst j
    exact ⟨q,by simp [represents,bind,g]⟩
  obtain ⟨z,b,f⟩ := l j
  exact ⟨z,by simpa [represents,bind,e] using And.intro b f⟩


def regular (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (v : Val N R O) (x : ℕ) (z : Obj A) :=
  ∃ p : Point A, represents B v x p ∧ elem p = z

theorem exactEq {x y : Obj A} (a : regular B v 0 x) (b : regular B v 1 y) :
    B.holds v equal ↔ x = y := by
  obtain ⟨p,t,rfl⟩ := a
  obtain ⟨q,s,rfl⟩ := b
  exact equal_iff t s

theorem exactMem {x y : Obj A} (a : regular B v 0 x) (b : regular B v 1 y) :
    B.holds v belong ↔ SetTree.mem x y := by
  obtain ⟨p,t,rfl⟩ := a
  obtain ⟨q,s,rfl⟩ := b
  exact belong_iff t s

theorem regular.sub {x : Obj A} {j : ℕ} (σ : ℕ → ℕ)
    (a : regular B v (σ j) x) : regular B (v.subst ⟨σ,σ,id⟩) j x := a

end Packed
end OmegaY.PTO.Gap.Aux.Joint
