import OneYTruth.OmegaPTO.PublicLayout
import OneYTruth.OmegaPTO.Native
import OmegaY.Expansion.DynamicsRowBound

/-! A concrete marked word strictly below a fixed first child. -/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion
open Expansion.Dynamics (GeneratedExpr Desc diagram diagram_build next_diagram_run earlier_branch)

variable {F : Frame} {K r n : Nat}

theorem layout (k : 0 < K) (s : Supply F K) (e : F.width = r+6+4*n+1) :
    Nonempty (Layout F K r n) := by
  let pos : Nat → Fin F.width := fun i => ⟨min i (r+6+4*n),by omega⟩
  have pv (i : Nat) (h : i ≤ r+6+4*n) : (pos i).val = i := min_eq_left h
  let C := fun x => pos (r+4+4*x)
  have cv (x : Nat) (l : x < n) : (C x).val = r+4+4*x := pv _ (by omega)
  have inc : ∀ ⦃x y⦄, x < y → y < n → C x < C y := by
    intro x y xy yn
    rw [Fin.lt_def,cv _ (xy.trans yn),cv _ yn]
    omega
  have late : ∀ ⦃x⦄, x < n → r ≤ (C x).val := by
    intro x xn
    rw [cv _ xn]
    omega
  let S := s.start k C inc late
  have pt : ∀ ⦃x⦄, x < n → (S.C x).val = r+4+4*x := fun {_} h => cv _ h
  refine ⟨k,s,S,pos 3,(fun x => pos (r+4+4*x+1)),(fun x => pos (r+4+4*x+2)),
    (fun x => pos (r+4+4*x+3)),pos (r+4+4*n),pos (r+5+4*n),pos (r+6+4*n),
    pv _ (by omega),pt,?_,?_,?_,pv _ (by omega),?_,?_,?_⟩
  · intro x h; rw [pt h]; exact pv _ (by omega)
  · intro x h; rw [pt h]; exact pv _ (by omega)
  · intro x h; rw [pt h]; exact pv _ (by omega)
  · rw [pv _ (by omega),pv _ (by omega)]; omega
  · rw [pv _ (by omega),pv _ (by omega)]; omega
  · rw [pv _ (by omega),e]

theorem earlier (K N : Nat) :
    Desc (child (root (K+1)) N).val (child (root (K+1)) (N+1)).val := by
  have size (i : Nat) : (Frame.ofMountain (diagram (child (root (K+1)) i).val)).width = i+1 :=
    (supply (N:=i) (K:=K) (next_diagram_run (root (K+1)).val i)).1
  refine (earlier_branch (root (K+1)).val (Nat.le_succ N)).eq_or_desc.resolve_left ?_
  intro h
  change (child (root (K+1)) N).val = (child (root (K+1)) (N+1)).val at h
  have e := size N
  rw [h,size (N+1)] at e
  omega

theorem initial (k : 0 < K) (r n : Nat) :
    ∃ (s : GeneratedExpr) (N : Nat) (A : Mountain),
      Desc s.val (child (root (K+1)) N).val ∧ build s.val.val = .ok A ∧
      MountainKeyDimension A K ∧ Nonempty (Layout (Frame.ofMountain A) K r n) := by
  let m := r+6+4*n
  let s := child (root (K+1)) m
  have run : expandDiagram [1,K+3] m = .ok (diagram s.val) :=
    next_diagram_run (root (K+1)).val m
  obtain ⟨w,h⟩ := supply run
  exact ⟨s,m+1,_,earlier K m,diagram_build s.val,(seed_support K m run).1,layout k h w⟩

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.initial
