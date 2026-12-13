import OneYTruth.OmegaPTO.StaticSplice
import OneYTruth.OmegaPTO.StaticSeedBound
import OneYTruth.OmegaPTO.Clique
import OneYTruth.OmegaPTO.NonemptyLabeling
import OmegaY.Expansion.ActualRepresentationDescent

/-! A finite-band witness bounds the lexicographic order type of
every strict initial segment below the corresponding first child. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion Expansion.Dynamics Ordinal

variable {K r n : Nat} {X : Type} [LinearOrder X] {W : Bands K r X}
namespace Static

theorem decrease {input : List Nat} {M M' : Mountain} {copies : Nat} {f : Nat → X}
    (build : Canonical.build input = .ok M) (ne : input ≠ [])
    (s : MountainKeyDimension M K) (run : expandDiagram input copies = .ok M')
    {h : (Frame.ofMountain M).Ordered} (old : Reads W h f)
    (h' : (Frame.ofMountain M').Ordered) :
    ∃ g : Nat → X, Reads W h' g ∧ ∀ i, i < M'.size → g i < f (M.size - 1) := by
  by_cases tr : input.getLast? = some 1 ∨ copies = 0
  · have eq : M.pop = M' := by
      have hr : expandDiagram input copies = .ok M.pop := by
        simp [expandDiagram,build,Except.mapError,tr]
      exact Except.ok.inj (hr.symm.trans run)
    subst M'
    refine ⟨f,reads_pop old _,?_⟩
    intro i l
    rw [Array.size_pop] at l
    exact old.inc l (show M.size - 1 < M.size by omega)
  obtain ⟨middle,last,hl,p,_,mi,mo,_⟩ :=
    nontrivial_representation_preparation build ne run tr
  subst M
  subst M'
  obtain ⟨g,new,small,_⟩ := splice p hl s old copies
  refine ⟨g,new,?_⟩
  intro i l
  rw [build_size p.initial_build,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact small i (l.trans_eq (p.spliceMountain_size _ _))

def Label (W : Bands K r X) (s : GeneratedExpr) (x : X) : Prop :=
  MountainKeyDimension (diagram s.val) K ∧
    ∃ f : Nat → X, Reads W (diagram_normal s.val).toOrdered f ∧
      x = f ((diagram s.val).size - 1)

theorem diagram_pos {s : GeneratedExpr} (ne : s.val.val ≠ []) : 0 < (diagram s.val).size := by
  rw [build_size (diagram_build s.val)]
  exact List.length_pos_iff.mpr ne

def labeling (W : Bands K r X) : NonemptyLabeling ((· < ·) : X → X → Prop) where
  label := Label W
  lower := by
    rintro s x ⟨dim,f,hold,rfl⟩ ne i pos
    have run : expandDiagram s.val.val i = .ok (diagram (child s i).val) :=
      next_diagram_run s.val i
    have l := diagram_pos pos
    obtain ⟨g,h,t⟩ := decrease (diagram_build s.val) ne dim run hold
      (diagram_normal (child s i).val).toOrdered
    exact ⟨_,⟨expandDiagram_key_dimension (diagram_build s.val) dim run,g,h,rfl⟩,
      t _ (Nat.sub_lt l Nat.one_pos)⟩

theorem initial_label (W : Bands K (n+3) X) :
    ∃ x, (labeling W).label (child (root (K+1)) n) x ∧ x < W.E := by
  let s := child (root (K+1)) n
  let M := diagram s.val
  let F := Frame.ofMountain M
  let h := (diagram_normal s.val).toOrdered
  have run : expandDiagram [1,K+3] n = .ok M := next_diagram_run (root (K+1)).val n
  obtain ⟨dim,bnd⟩ := seed_support K n run
  obtain ⟨a,m,low,full⟩ := W.clique F.width
  let f : Nat → X := fun j => if hj : j < F.width then a ⟨j,hj⟩ else W.p
  have fa (i : Fin F.width) : f i.val = a i := dif_pos i.isLt
  have inc : Inc F.width f := by
    intro i j ij jn
    rw [show f i = _ from fa ⟨i,ij.trans jn⟩,show f j = _ from fa ⟨j,jn⟩]
    exact m ij
  have read : Reads W h f := by
    refine ⟨inc,?_⟩
    intro e
    have le : band K e < n+2 := Nat.lt_succ_of_le (bnd e.lower)
    have rel := full e.parent.1 e.lower.1 (rawParent_column_lt h e.parent_eq) _ le
    rw [← fa,← fa] at rel
    exact W.weaken rel (fits _ inc) (le_high _)
  refine ⟨f (M.size-1),⟨dim,f,read,rfl⟩,?_⟩
  dsimp only [f]
  split
  · exact low _
  · exact W.lt

end Static

/-- The external rank comparison only needs well-foundedness of the
specific witness. Neither countability nor computability is used here. -/
theorem Bands.child_lt [WellFoundedLT X] (W : Bands K (n+3) X) :
    rho (child (root (K+1)) n) < typeLT X :=
  (Static.labeling W).child_bound (Static.initial_label W)

end OmegaY.PTO

#print axioms OmegaY.PTO.Bands.child_lt
