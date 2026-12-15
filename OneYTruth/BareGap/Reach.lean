import OneYTruth.BareGap.Guarded

/-! Two modes of the first recursive symbol. Equal extra ordinal
arguments select the test for fitting a graph below a stage.
Other tuples are available for the first history. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

open Ranking
def dual (p : F 0 (r+1) 3) : F 0 (r+1) 3 :=
  ((F.atom (.same 1 2)).imp (Ranking.body 0 r 2)).both
    ((F.atom (.same 1 2)).neg.imp p)

def Paired (S : Signature 0 (r+1) 3) := ∃ p, S.body 0 = dual p

namespace StepModel
variable [LinearOrder O] (h : StepModel B S) (first : Paired S)
include h first

theorem rule (A : Raw B.test) (d : O) (X : R) (a : O) (x : N) :
    reach B d X a x ↔ ∀ y, B.mem (A.pair y x) X → ∃ b, b < a ∧ reach B d X b y := by
  let u : Args 3 N R O := ⟨fun _ => x,fun _ => X,fun _ => d⟩
  let t : Keys 0 O := fun _ => a
  have hr := h.recursion 0 t u
  obtain ⟨p,m⟩ := first
  rw [m,and_iff_right (h.diagonal _),dual,F.holds_both,Frame.holds,Frame.holds] at hr
  have eq : (B.mask 0 t).holds (u.put t) (.atom (.same 1 2)) :=
    (h.o d d).mpr rfl
  have e := hr.trans (and_iff_left (fun (l : ¬ (B.mask 0 t).holds (u.put t)
    (.atom (.same 1 2))) => (l eq).elim))
  refine e.trans ((imp_iff_right eq).trans ?_)
  rw [Ranking.body,Frame.holds]
  refine forall_congr' fun y => ?_
  rw [Frame.holds,read_edge (B:=B.mask 0 t) A,F.ex_ord]
  refine imp_congr ?_ (exists_congr fun b => ?_)
  · simp [Frame.mask,u,Args.put]
  change (B.mask 0 (fun _ => a)).rel 0 _ _ ↔ _
  simp only [Val.arg,args,comp_def,update_self,update_of_ne (by decide : (1:ℕ) ≠ 2)]
  rw [h.mask_eq]
  rfl
end StepModel

namespace Reach
variable [LinearOrder O] (h : StepModel B S) (first : Paired S)
include h
theorem admitted (X : R) (d : O) (z : N) :
    B.sets (fun x => ∃ a, reach B d X a x) := by
  let v : Val N R O := ⟨fun _ => z,fun _ => X,fun _ => d⟩
  have p := h.toNormal.comp v 0 1 (F.ex .ord 0 ((pred 0 0 1 0 : F 0 (r+1) 3))) (by
    simp [F.ex,F.free,F.neg,F.bot,pred,args,Atom.used])
  simpa only [v,F.ex_ord,read_pred,update_self,update_of_ne (by decide : (1:ℕ) ≠ 0)] using p

theorem bounded (g : Diagram A) {X : R} (e : names B g.rel X) (d : O) (x : N)
    (w : ∀ y, Link g y x → ∃ a, reach B d X a y) :
    ∃ b, ∀ y, ∃ a, a < b ∧ (Link g y x → reach B d X a y) := by
  let v : Val N R O := ⟨fun _ => x,fun _ => X,fun _ => d⟩
  apply h.bound v 1 0 (.imp (edge 0 1 0) (pred 0 1 1 0))
    (fun y a => Link g y x → reach B d X a y)
  · intro y a
    rw [Frame.holds,read_edge A.raw,read_pred]
    simp [v,Link,SetTree.Edge,named e]
  intro y
  by_cases l : Link g y x
  · obtain ⟨a,p⟩ := w y l
    exact ⟨a,fun _ => p⟩
  exact ⟨d,fun e => (l e).elim⟩

include first
theorem total (g : Diagram A) {X : R} (e : names B g.rel X) (d : O) (x : N) :
    ∃ a, reach B d X a x := by
  refine g.ind _ (admitted h X d x) ?_ x
  intro t ih
  obtain ⟨b,l⟩ := bounded h g e d t ih
  refine ⟨b,(h.rule first A.raw d X b t).mpr ?_⟩
  intro y m
  obtain ⟨a,n,p⟩ := l y
  exact ⟨a,n,p ((named e _).mp m)⟩

omit first in
theorem test (A : SetTree.Arithmetic B.test B.sets) (X Y : R) (d f : O)
    (c : SetTree.R B.sets) :
    B.sets (fun i => ∀ j, Edge A c i j → ∀ a, reach B d X a i → reach B f Y a j) := by
  obtain ⟨Z,e⟩ := exists_name (B:=B) c
  let v : Val N R O := ⟨fun _ => A.raw.zero,fun i => if i = 0 then X else if i = 1 then Y else Z,
    fun i => if i = 1 then d else f⟩
  let q : F 0 (r+1) 3 := .all .num 1 (.imp (edge 2 0 1)
    (.all .ord 0 (.imp (pred 0 0 1 0) (pred 1 1 2 0))))
  have u := h.toNormal.comp v 0 3 q (by
    simp [q,edge,pred,F.both,F.bot,F.neg,F.ex,F.free,Atom.used,args])
  suffices w : (fun i => B.holds {v with num := update v.num 0 i} q) =
      (fun i => ∀ j, Edge A c i j → ∀ a, reach B d X a i → reach B f Y a j) by
    rw [← w]
    exact u
  funext i
  apply propext
  simp only [q,Frame.holds,read_edge A.raw,read_pred]
  simp [v,Edge,named e]


theorem simulate {g t : Diagram A} {X Y : R} (e : names B g.rel X) (z : names B t.rel Y)
    (d f : O) (c : SetTree.R B.sets) (b : Bisim g t (Edge A c)) (i j : N) (l : Edge A c i j) :
    ∀ a, reach B d X a i → reach B f Y a j := by
  refine g.ind _ (test h A X Y d f c) ?_ i j l
  intro u ih v m a p
  rw [h.rule first A.raw] at p ⊢
  intro y b'
  obtain ⟨x,q,r⟩ := (b _ _ m).2 y ((named z _).mp b')
  obtain ⟨o,lt,s⟩ := p _ ((named e _).mpr q)
  exact ⟨o,lt,ih x q y r o s⟩

theorem invariant {p q : Point A} {X Y : R} (e : names B p.graph.rel X) (z : names B q.graph.rel Y)
    (d f : O) (m : Same p q) (a : O) :
    reach B d X a p.root ↔ reach B f Y a q.root := by
  obtain ⟨c,l,t⟩ := m
  obtain ⟨c',l',t'⟩ := (show Same p q from ⟨c,l,t⟩).symm
  exact ⟨simulate h first e z d f c l _ _ t a,simulate h first z e f d c' l' _ _ t' a⟩

def fits (d : O) (u : Obj A) (a : O) :=
  ∃ p : Point A, elem p = u ∧ ∃ X, names B p.graph.rel X ∧ reach B d X a p.root

theorem fits_iff {p : Point A} {X : R} (e : names B p.graph.rel X) (d a : O) :
    fits d (elem p) a ↔ reach B d X a p.root := by
  constructor
  · rintro ⟨q,m,Y,z,l⟩
    exact (invariant h first z e d d (SetTree.elem_eq.mp m) a).mp l
  exact fun t => ⟨p,rfl,X,e,t⟩


theorem covers (d : O) (u : Obj A) : ∃ a, fits d u a := by
  obtain ⟨p,rfl⟩ := SetTree.points u
  obtain ⟨X,e⟩ := exists_name (B:=B) p.graph.rel
  obtain ⟨a,q⟩ := total h first p.graph e d p.root
  exact ⟨a,p,rfl,X,e,q⟩

theorem smaller (d : O) {u v : Obj A} (m : SetTree.mem u v) {a : O} (p : fits d v a) :
    ∃ b, b < a ∧ fits d u b := by
  obtain ⟨q,rfl,x,l,rfl⟩ := m
  obtain ⟨X,e⟩ := exists_name (B:=B) q.graph.rel
  have r := (fits_iff h first e d _).mp p
  obtain ⟨b,n,t⟩ := (h.rule first A.raw _ _ _ _).mp r x ((named e _).mpr l)
  exact ⟨b,n,SetTree.child q x,rfl,X,e,t⟩

#print axioms covers
#print axioms smaller
end Reach
end OmegaY.PTO.Gap.Aux.Joint
