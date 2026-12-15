import OneYTruth.BareGap.Visible

/-! A single use of set induction gives independence from the stage. For an earlier block no masking is present. Within a block the smaller object fits strictly earlier. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

variable [LinearOrder O] {c : Codes r} (h : StepModel B (program c))
    {d e : O} (ne : d ≠ e)
include h

theorem transparent (i : Fin (r+1)) (u : Keys 1 (Obj A)) (a : O)
    (ok : available B d (u 1) a)
    (ih : ∀ y, SetTree.mem y (u 1) → stable B i d e y) :
    history (B.mask i (fun _ => a)) i d e u (flat A c.early) =
      history B i d e u (flat A c.early) := by
  funext t z
  apply propext
  unfold history
  refine and_congr_right fun time => or_congr (and_congr_right fun eq => ?_)
    (or_congr Iff.rfl (exists_congr fun j => and_congr_right fun lt => ?_))
  · have l : SetTree.mem (ofLex t 1) (u 1) :=
      (time.resolve_left (fun m => SetTree.irrefl _ (eq ▸ m))).2
    obtain ⟨b,v,m⟩ := ok
    obtain ⟨g,w,x⟩ := Reach.smaller h (paired c) d l m
    erw [hit_mask h]
    exact ⟨fun ⟨_,_,y⟩ => ⟨_,y⟩,fun y => ⟨b,fun _ => v,ih _ l _ _ b ⟨g,w,x⟩ y⟩⟩
  erw [hit_mask h]
  simp only [lt.ne,false_implies,true_and]
  rfl

def compute (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (c : Codes r) (i : Fin (r+1)) (d e : O) (x : Vec (Obj A)) :=
  flat A (c.active i) (toLex ![x 0,x 1]) (x 2) ∧
  c.step.eval SetTree.mem id (history B i d e ![x 0,x 1] (flat A c.early))
    (fun _ => x 2) (Script.addr ![x 0,x 1])

include ne
theorem stage (i : Fin (r+1)) (a : O) (x : Vec (Obj A))
    (ok : available B d (x 1) a)
    (ih : ∀ y, SetTree.mem y (x 1) → stable B i d e y) :
    dataAt B i d e a x ↔ compute B c i d e x := by
  erw [rule h i ne,evalAt,and_iff_right ok,transparent h i ![x 0,x 1] a ok ih]
  rfl

variable [Nonempty N] [Nonempty R] [Nonempty O]

theorem independent (i : Fin (r+1)) : ∀ x : Obj A, stable B i d e x := by
  apply Class.induct h.plain (stable_class h i d e)
  intro x ih s z a ok y
  obtain ⟨b,v⟩ := y
  exact (stage h ne i a ![s,x,z] ok ih).mpr
    ((stage h ne i b ![s,x,z] ((rule h i ne _ _).mp v).1 ih).mp v)

theorem unfolds (i : Fin (r+1)) (x : Vec (Obj A)) :
    hit B i d e x ↔ compute B c i d e x := by
  have ih := fun y (_ : SetTree.mem y (x 1)) => independent h ne i y
  constructor
  · rintro ⟨a,v⟩
    exact (stage h ne i a x ((rule h i ne _ _).mp v).1 ih).mp v
  intro v
  obtain ⟨b,w⟩ := Reach.covers h (paired c) d (x 1)
  obtain ⟨a,l⟩ := h.later ⟨fun _ => Classical.arbitrary N,fun _ => Classical.arbitrary R,
    fun _ => d⟩ b
  exact ⟨a,(stage h ne i a x ⟨b,l,w⟩ ih).mpr v⟩

#print axioms independent

#print axioms unfolds
end Packed
end OmegaY.PTO.Gap.Aux.Joint
