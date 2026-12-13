import OneYTruth.OmegaPTO.ZeroNativeStart
import OneYTruth.OmegaPTO.ZeroNativePay
import OneYTruth.OmegaPTO.ZeroNativeReset

/-!
# The zero-coordinate lower bound

For a requested comparison x > y in the fair order, wait to a finite
stage where both points are present. Only then request the corresponding
number of helpers. All moves before the reset are strict descendants.
-/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

variable {r x y N : Nat} {s : Stage 0 r}
  {A B : Mountain} {v : GeneratedExpr}

variable {m n : Nat}

theorem Marked.wait (h : Marked (atTime 0 r m) x v) (l : m ≤ n) :
    ∃ u, Loaded (atTime 0 r n) x u 1 ∧ Desc u.val v.val := by
  have aux (k : Nat) (kn : k ≤ n-m) :
      ∃ u, Loaded (atTime 0 r (m+k)) x u (n-m-k+1) ∧ Desc u.val v.val := by
    induction k with
    | zero => exact h.load _
    | succ k ih =>
      obtain ⟨u,f,e⟩ := ih (by omega)
      rw [show n-m-k+1 = n-m-(k+1)+1+1 by omega] at f
      obtain ⟨w,g,q⟩ := f.pay (event 0 r (m+k))
      exact ⟨w,g,q.trans e⟩
  simpa only [Nat.add_sub_of_le l,Nat.sub_self] using aux (n-m) le_rfl

theorem Marked.live (h : Marked s x v) : x < s.n := by
  obtain ⟨_,D,_⟩ := h
  exact D.live

theorem simulation (r : Nat) : ∃ w N,
    Nonempty (Run (Fair.Lt 0 r) 1 w) ∧ Desc w.val (child (root 1) N).val := by
  obtain ⟨w,N,h,t⟩ := start r
  refine ⟨w,N,⟨⟨Fair.birth,fun m x u => Marked (atTime 0 r m) x u,
    h,(address 0 r).last,?_⟩⟩,t⟩
  intro m x u p y yx n mn yn
  have a : y < (atTime 0 r n).n := alive yn
  have b : x < (atTime 0 r n).n := p.live.trans_le ((Fair.width (K:=0) (r:=r)).monotone mn)
  obtain ⟨z,f,q⟩ := p.wait mn
  obtain ⟨v,g,d⟩ := f.reset (N:=0) a ((at_iff a b).mp yx)
  exact ⟨v,g,d.trans q⟩

theorem below (r : Nat) : Ordinal.type (Fair.Lt 0 r) < b 1 := by
  obtain ⟨_,_,⟨s⟩,e⟩ := simulation r
  exact s.below_seed e

theorem exact_scale : scale 0 = b 1 := by
  apply le_antisymm _ (b_le_scale 0)
  apply (fair_lub 0).2
  rintro _ ⟨r,rfl⟩
  exact (below r).le

end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.exact_scale
