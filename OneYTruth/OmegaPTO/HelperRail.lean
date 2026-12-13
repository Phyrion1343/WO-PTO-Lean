import OneYTruth.OmegaPTO.HelperBlock

/-! Produce an arbitrary reserve after the marked word has already
been fixed. Only the first n boundaries of the n-copy run are used. -/
namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr GeneratedExpr)

variable {A B : Mountain} {v : List Nat} {a b i j k last : Nat} {front : List Nat}
  {x y : Fin (Frame.ofMountain A).width}

theorem at_next (h : build v = .ok A) (n : (Frame.ofMountain A).Normal)
    (c : x.val + 1 = y.val)
    (l : (Frame.ofMountain A).value (bottom n x) < (Frame.ofMountain A).value (bottom n y)) :
    Path (Frame.ofMountain A) floorRow x y := by
  refine .one ((bottom_leg_iff h n).mpr ⟨show x.val < y.val by omega,l,?_⟩)
  intro z xz zy
  rw [Fin.lt_def] at xz zy
  omega

theorem prior_value (h : Shared A B k) (n : (Frame.ofMountain A).Normal)
    (m : (Frame.ofMountain B).Normal) (e : x.val < k) :
    ∃ z : Fin (Frame.ofMountain B).width, z.val = x.val ∧
      (Frame.ofMountain B).value (bottom m z) = (Frame.ofMountain A).value (bottom n x) := by
  obtain ⟨w,tw⟩ := h.twin (b:=bottom n x) e
  refine ⟨w.1,tw.column,?_⟩
  have id : bottom m w.1 = w := by
    apply Executable.ref_injective
    rw [tw.addr]
    exact congrArg (fun i => Ref.mk i 1) tw.column
  rw [id]
  exact tw.value

theorem lift_ground (h : Shared A B k) (n : (Frame.ofMountain A).Normal)
    (m : (Frame.ofMountain B).Normal) (e : b < k) (p : Ground (Frame.ofMountain A) a b) :
    Ground (Frame.ofMountain B) a b := by
  obtain ⟨x,y,rfl,rfl,s⟩ := p
  exact h.path n m s e

variable (p : Preparation front last) (l : 1 < last)

theorem first_links (t : Fin (Frame.ofMountain p.initial).width) (ct : t.val + 1 = front.length)
    (d : (Frame.ofMountain p.initial).value (bottom (build_normal_of_success p.initial_build) t)
      + 1 < last) :
    Ground (Frame.ofMountain p.reduced) t.val front.length ∧
    Ground (Frame.ofMountain p.reduced) p.root.column front.length := by
  let n := build_normal_of_success p.initial_build
  let m := build_normal_of_success p.reduced_build
  have s : Shared p.initial p.reduced front.length :=
    fun _ h => build_changed_last_preserves_prefix p.initial_build p.reduced_build h
  obtain ⟨z,cz,eq⟩ := prior_value s n m (x:=t) (by omega)
  obtain ⟨y,cy⟩ := last_col p.reduced_build
  have v := final_bottom p.reduced_build m cy
  have e := at_next p.reduced_build m (x:=z) (y:=y) (by omega) (by omega)
  have g : Ground (Frame.ofMountain p.reduced) t.val front.length := ⟨z,y,cz,cy,e⟩
  refine ⟨g,?_⟩
  rcases lt_or_eq_of_le (show p.root.column ≤ t.val by have := p.root_before_last; omega) with h|h
  · have l' : 1 < last := by omega
    obtain ⟨r⟩ := p.root_geometry l'
    have cr : r.rootNode.1.val = p.root.column := congrArg Ref.column r.root_ref
    have cl := r.lower_column
    have a : Path (Frame.ofMountain p.initial) floorRow r.rootNode.1 r.lower.1 :=
      (Path.one (β:=(Frame.ofMountain p.initial).aboveHeight r.lower)
        ⟨r.lower,r.rootNode,rfl,rfl,r.lower_parent,rfl⟩).at_bottom n
    have init := final_bottom p.initial_build n cl
    have b := at_next p.initial_build n (x:=t) (y:=r.lower.1) (by omega) (by omega)
    have c := a.suffix b n (show r.rootNode.1.val < t.val by omega)
    exact (lift_ground s n m (show t.val < front.length by omega) ⟨_,_,cr,rfl,c⟩).trans g
  · exact h.symm ▸ g

theorem chain {N : Nat} (pos : 0 < N)
    (t : Fin (Frame.ofMountain p.initial).width) (ct : t.val + 1 = front.length)
    (d : (Frame.ofMountain p.initial).value (bottom (build_normal_of_success p.initial_build) t)
      + 1 < last) :
    let F := Frame.ofMountain (p.spliceMountain l N)
    Ground F t.val (boundary p 0) ∧
    (∀ i, i+1 < N → Ground F (boundary p i) (boundary p (i+1))) := by
  have n := expandDiagram_normal (build_success_legal p.initial_build)
    (p.expandDiagram_eq_spliceMountain l pos)
  obtain ⟨a,x,y,cx,cy,h⟩ := first_links p t ct d
  have s : PreservesColumns p.reduced (p.spliceMountain l N) := by
    simpa only [p.physicalBlock_zero] using persists p l pos
  have same : boundary p 0 = front.length := by simp [boundary,Splice.blockWidth]
  refine ⟨?_,fun i h' => advance p l h' n cx cy h⟩
  rw [same]
  exact lift_ground (k:=p.reduced.size) (fun i e => (s i e).symm)
    (build_normal_of_success p.reduced_build) n (by rw [p.reduced_size_eq]; omega) a

end OmegaY.PTO.Helpers
#print axioms OmegaY.PTO.Helpers.chain

