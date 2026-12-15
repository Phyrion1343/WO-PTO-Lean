import OneYTruth.BareGap.BandRank

/-! Rank transfer at a fixed position uses the positive instance there. Totality uses the cofinal rule. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Ranking
namespace Fit
variable (i : Fin (r+1)) [LinearOrder O] (h : StepModel B S) (first : Paired S)
include h
theorem admitted (X : R) (d : O) (z : N) :
    B.sets (fun x => ∃ a, hits B i d X a x) := by
  let v : Val N R O := ⟨fun _ => z,fun _ => X,fun _ => d⟩
  have p := h.toNormal.comp v 0 1 (F.ex .ord 0 ((checkAt i 0 0 1 0 : F 0 (r+1) 3))) (by
    simp [F.ex,F.free,F.neg,F.bot,checkAt,args,Atom.used])
  simpa only [v,F.ex_ord,reads,update_self,update_of_ne (by decide : (1:ℕ) ≠ 0)] using p

theorem bounded (g : Diagram A) {X : R} (e : names B g.rel X) (d : O) (x : N)
    (w : ∀ y, Link g y x → ∃ a, hits B i d X a y) :
    ∃ b, ∀ y, ∃ a, a < b ∧ (Link g y x → hits B i d X a y) := by
  let v : Val N R O := ⟨fun _ => x,fun _ => X,fun _ => d⟩
  apply h.bound v 1 0 (.imp (edge 0 1 0) (checkAt i 0 1 1 0))
    (fun y a => Link g y x → hits B i d X a y)
  · intro y a
    rw [Frame.holds,read_edge A.raw,reads]
    simp [v,Link,SetTree.Edge,named e]
  intro y
  by_cases l : Link g y x
  · obtain ⟨a,p⟩ := w y l
    exact ⟨a,fun _ => p⟩
  exact ⟨d,fun e => (l e).elim⟩

include first
theorem total (g : Diagram A) {X : R} (e : names B g.rel X) (d : O) (x : N) :
    ∃ a, hits B i d X a x := by
  refine g.ind _ (admitted i h X d x) ?_ x
  intro t ih
  obtain ⟨b,l⟩ := bounded i h g e d t ih
  obtain ⟨c,_,p⟩ := h.above first i A.raw d X b t (by
    intro y m
    obtain ⟨a,n,p⟩ := l y
    exact ⟨a,n,p ((named e _).mp m)⟩)
  exact ⟨c,p⟩


omit first in
theorem test (A : SetTree.Arithmetic B.test B.sets) (X Y : R) (d f : O)
    (c : SetTree.R B.sets) :
    B.sets (fun idx => ∀ j, Edge A c idx j → ∀ a, hits B i d X a idx → hits B i f Y a j) := by
  obtain ⟨Z,e⟩ := exists_name (B:=B) c
  let v : Val N R O := ⟨fun _ => A.raw.zero,fun idx => if idx = 0 then X else if idx = 1 then Y else Z,
    fun idx => if idx = 1 then d else f⟩
  let q : F 0 (r+1) 3 := .all .num 1 (.imp (edge 2 0 1)
    (.all .ord 0 (.imp (checkAt i 0 0 1 0) (checkAt i 1 1 2 0))))
  have u := h.toNormal.comp v 0 3 q (by
    simp [q,edge,checkAt,F.both,F.bot,F.neg,F.ex,F.free,Atom.used,args])
  suffices w : (fun idx => B.holds {v with num := update v.num 0 idx} q) =
      (fun idx => ∀ j, Edge A c idx j → ∀ a, hits B i d X a idx → hits B i f Y a j) by
    rw [← w]
    exact u
  funext idx
  apply propext
  simp only [q,Frame.holds,read_edge A.raw,reads]
  simp [v,Edge,named e]


theorem simulate {g t : Diagram A} {X Y : R} (e : names B g.rel X) (z : names B t.rel Y)
    (d f : O) (c : SetTree.R B.sets) (b : Bisim g t (Edge A c)) (idx j : N) (l : Edge A c idx j) :
    ∀ a, hits B i d X a idx → hits B i f Y a j := by
  refine g.ind _ (test i h A X Y d f c) ?_ idx j l
  intro u ih v m a p
  have q' := h.out first i A.raw _ _ _ _ p
  apply (h.graph first i A.raw _ _ _ _ (h.recursion i a ⟨_,p⟩ _)).mpr
  intro y b'
  obtain ⟨x,q,r⟩ := (b _ _ m).2 y ((named z _).mp b')
  obtain ⟨o,lt,s⟩ := q' _ ((named e _).mpr q)
  exact ⟨o,lt,ih x q y r o s⟩

theorem invariant {p q : Point A} {X Y : R} (e : names B p.graph.rel X) (z : names B q.graph.rel Y)
    (d f : O) (m : Same p q) (a : O) :
    hits B i d X a p.root ↔ hits B i f Y a q.root := by
  obtain ⟨c,l,t⟩ := m
  obtain ⟨c',l',t'⟩ := (show Same p q from ⟨c,l,t⟩).symm
  exact ⟨simulate i h first e z d f c l _ _ t a,simulate i h first z e f d c' l' _ _ t' a⟩

def fits (d : O) (u : Obj A) (a : O) :=
  ∃ p : Point A, elem p = u ∧ ∃ X, names B p.graph.rel X ∧ hits B i d X a p.root

theorem fits_iff {p : Point A} {X : R} (e : names B p.graph.rel X) (d a : O) :
    fits i d (elem p) a ↔ hits B i d X a p.root := by
  constructor
  · rintro ⟨q,m,Y,z,l⟩
    exact (invariant i h first z e d d (SetTree.elem_eq.mp m) a).mp l
  exact fun t => ⟨p,rfl,X,e,t⟩


theorem covers (d : O) (u : Obj A) : ∃ a, fits i d u a := by
  obtain ⟨p,rfl⟩ := SetTree.points u
  obtain ⟨X,e⟩ := exists_name (B:=B) p.graph.rel
  obtain ⟨a,q⟩ := total i h first p.graph e d p.root
  exact ⟨a,p,rfl,X,e,q⟩

theorem smaller (d : O) {u v : Obj A} (m : SetTree.mem u v) {a : O} (p : fits i d v a) :
    ∃ b, b < a ∧ fits i d u b := by
  obtain ⟨q,rfl,x,l,rfl⟩ := m
  obtain ⟨X,e⟩ := exists_name (B:=B) q.graph.rel
  have r := (fits_iff i h first e d _).mp p
  obtain ⟨b,n,t⟩ := h.out first i A.raw _ _ _ _ r x ((named e _).mpr l)
  exact ⟨b,n,SetTree.child q x,rfl,X,e,t⟩

#print axioms covers
#print axioms smaller
end Fit

end OmegaY.PTO.Gap.Aux.Joint.Sparse
