import OneYTruth.OmegaPTO.ZeroNativeBoard

/-! The two-point stage and a genuine marked word below a fixed child. -/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc diagram diagram_build next_diagram_run)

variable {F : Frame} {r x y : Nat} {s : Stage 0 r} {a : Fin F.width}

theorem level_exists (h : Public.Supply F 0) (i : Nat) (a : Fin F.width)
    (l : i ≤ a.val) : Occurs F a (level i) := by
  induction i generalizing a with
  | zero => exact h.bottom_at a
  | succ i ih => exact h.propagate ih le_rfl a l

theorem start (r : Nat) :
    ∃ (v : GeneratedExpr) (N : Nat), Marked (atTime 0 r 0) 1 v ∧
      Desc v.val (child (root 1) N).val := by
  let m := r+7
  let v := child (root 1) m
  let A := diagram v.val
  let F := Frame.ofMountain A
  have run : expandDiagram [1,0+3] m = .ok A :=
    next_diagram_run (root 1).val m
  obtain ⟨sz,h⟩ := Public.supply (K:=0) run
  change F.width = r+7+1 at sz
  let C := fun x => (⟨r+3+min x 1,by omega⟩ : Fin F.width)
  let t : Fin F.width := ⟨r+5,by omega⟩
  let j : Fin F.width := ⟨r+7,by omega⟩
  have low (a) : 1 ≤ (C a).val := by simp only [C]; omega
  have before (a) : C a < t := by simp only [C,t,Fin.lt_def]; omega
  have lt : C 0 < C 1 := by simp only [C,Fin.lt_def]; omega
  have chain : ∀ {a b : Nat}, a < b → b < 2 → Path F secondRow (C a) (C b) := by
    intro a b ab bn
    rw [show a = 0 by omega,show b = 1 by omega]
    exact h.second_path lt (low _)
  have link : ∀ {i q a b}, (atTime 0 r 0).A i q a b → Path F (layer i) (C a) (C b) := by
    intro i q a b p
    obtain ⟨l,_,rfl,rfl⟩ := (show Fair.seed 0 (r+1) i q a b from p)
    exact h.paths lt (level_exists h (i+2) _ (by simp only [C]; omega)) le_rfl
  let B : Board F (atTime 0 r 0) 1 :=
    ⟨C,t,by change 1 < 2; decide,chain,fun {_} _ => h.first_path (before _),
      fun {_} _ => h.second_path (before _) (low _),link⟩
  exact ⟨v,m+1,⟨A,B,j,diagram_build _,h.second_path (show t < j by simp only [Fin.lt_def,t,j]; omega)
      (show 1 ≤ t.val by simp only [t]; omega)⟩,Public.earlier 0 m⟩

end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.start
