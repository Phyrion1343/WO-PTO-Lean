import OneYTruth.OmegaPTO.TableTravel
import OneYTruth.OmegaPTO.Bounds

/-!
# Reduction of the positive graph comparison to the finite MAX calculus

The native geometric hypothesis is stated only for saturated tables.
It needs seven initial points, a marker at the last one and 2r+1 bands.
The input to the descent theorem contains no terminal key symbols or
fair-queue requirements.
-/
namespace OmegaY.PTO

open Expansion Dynamics Ordinal Table

structure Sentinel (K r : Nat) (w : GeneratedExpr) where
  marked : Nat → Table K → Nat → GeneratedExpr → Prop
  start : marked 7 (complete K) 6 w
  lower : ∀ {n m M N x s e}, marked n M x s → Travel r n M m N e →
    ∀ y, y < e x → ∃ t, marked m N y t ∧ Desc t.val s.val

/-- The remaining geometric obligation is uniform over all finite
preparations starting with the same initial certification. -/
def Seven (K r : Nat) : Prop :=
  ∃ w N, Nonempty (Sentinel K r w) ∧ Desc w.val (child (root (K+1)) N).val

namespace Positive.Program
variable {K r : Nat} {p : Program K r} {X : Type} {R : X → X → Prop} {E : X}
  {w : GeneratedExpr}

def Play.run (z : p.Play) (d : p.Address R E) (h : Sentinel K (2*r+1) w) : Run R E w where
  born := d.born
  marked := fun m x s => d.born x ≤ m ∧
    h.marked (z.scene m).m (z.scene m).M (z.embed d m x) s
  start := by
    refine ⟨d.top.le,?_⟩
    unfold Play.embed
    rw [z.start,d.init]
    exact h.start
  last := d.last
  reset := by
    rintro m x s ⟨xm,mark⟩ y l n mn yn
    obtain ⟨e,t,f⟩ := z.travel d mn
    have lt := z.lt d yn (xm.trans mn) l
    rw [f x xm] at lt
    obtain ⟨u,mark',desc⟩ := h.lower mark t _ lt
    exact ⟨u,⟨yn,mark'⟩,desc⟩

theorem Address.simulation (d : p.Address R E) (h : Seven K (2*r+1)) :
    ∃ w N, Nonempty (Run R E w) ∧ Desc w.val (child (root (K+1)) N).val := by
  obtain ⟨z⟩ := p.plays
  obtain ⟨w,N,⟨g⟩,l⟩ := h
  exact ⟨w,N,⟨z.run d g⟩,l⟩

theorem Address.wellFounded (d : p.Address R E) (h : Seven K (2*r+1)) :
    WellFounded R := by
  obtain ⟨_,_,⟨z⟩,_⟩ := d.simulation h
  exact z.wellFounded

theorem Address.lt_seed [IsWellOrder X R] (d : p.Address R E) (h : Seven K (2*r+1)) :
    type R < b (K+1) := by
  obtain ⟨_,_,⟨z⟩,l⟩ := d.simulation h
  exact z.below_seed l

end Positive.Program
end OmegaY.PTO
#print axioms OmegaY.PTO.Positive.Program.Address.simulation
#print axioms OmegaY.PTO.Positive.Program.Address.lt_seed

