import OneYTruth.Gap.AuxRank
import OneYTruth.Gap.SetTreeQuotient

/-! Apply the guarded equation to each node of an internal diagram.
This form of the proof also works for diagrams with repeated codes
and with no linearity assumption. -/
namespace OmegaY.PTO.Gap.Aux.Ranking
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}
  {B : Frame K (r+1) (m+1) N R O} {S : Signature K (r+1) (m+1)}

open SetTree (Diagram Point Link Obj elem)
variable {A : SetTree.Arithmetic B.test B.sets}

def names (B : Frame K (r+1) (m+1) N R O) (c : SetTree.R B.sets) (X : R) :=
  B.read X = c.val

theorem exists_name (c : SetTree.R B.sets) : ∃ X, names B c X := c.property

theorem named {c : SetTree.R B.sets} {X : R} (e : names B c X) (x : N) :
    B.mem x X ↔ c.val x :=
  Iff.of_eq (congrFun e x)

theorem read_pred (B : Frame K (r+1) (m+1) N R O) (v : Val N R O) (X x d a : ℕ) :
    B.holds v (pred X x d a) ↔ reach B (v.ord d) (v.real X) (v.ord a) (v.num x) := Iff.rfl

variable [LinearOrder O] (h : Good B S) (first : S.body 0 = body K r m)
include h
theorem admitted (X : R) (d : O) (z : N) :
    B.sets (fun x => ∃ a, reach B d X a x) := by
  let v : Val N R O := ⟨fun _ => z,fun _ => X,fun _ => d⟩
  have p := h.comp v 0 1 (F.ex .ord 0 (pred 0 0 1 0)) (by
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
  refine ⟨b,(rule h first A.raw d X b t).mpr ?_⟩
  intro y m
  obtain ⟨a,n,p⟩ := l y
  exact ⟨a,n,p ((named e _).mp m)⟩

theorem minimum (p : Point A) {X : R} (e : names B p.graph.rel X) (d : O) :
    ∃ a, reach B d X a p.root ∧ ∀ b, reach B d X b p.root → a ≤ b := by
  let v : Val N R O := ⟨fun _ => p.root,fun _ => X,fun _ => d⟩
  apply h.least v 0 (pred 0 0 1 0) _ _ (total h first p.graph e d p.root)
  intro a
  simp [v,read_pred]

#print axioms admitted
#print axioms bounded
#print axioms minimum
end OmegaY.PTO.Gap.Aux.Ranking
