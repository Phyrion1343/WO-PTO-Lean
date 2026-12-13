import OneYTruth.OmegaPTO.HelperGap
import OneYTruth.OmegaPTO.HelperTrim

namespace OmegaY.PTO.Helpers
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (GeneratedExpr Desc)

theorem supply {s : GeneratedExpr} {A : Mountain} (ha : build s.val.val = .ok A)
    {t j : Fin (Frame.ofMountain A).width} (tj : Path (Frame.ofMountain A) secondRow t j)
    (N : Nat) :
    ∃ (s' : GeneratedExpr) (B : Mountain) (u : Fin (Frame.ofMountain B).width),
      Desc s'.val s.val ∧ build s'.val.val = .ok B ∧ Shared A B (t.val+1) ∧
      u.val = t.val ∧ Nonempty (Reserve (Frame.ofMountain B) u (N+1)) := by
  obtain ⟨v,B,front,last,path,e,hb,sh,len⟩ := trim ha j
  have old := build_normal_of_success ha
  have lt : t.val < j.val := tj.lt old.toOrdered
  obtain ⟨x,y,cx,cy,a⟩ := sh.path old (build_normal_of_success hb) tj (Nat.lt_succ_self _)
  have endcol := cy.trans len.symm
  have l : 1 < last := by
    have g := gap (build_normal_of_success hb) (a.at_bottom (build_normal_of_success hb)) (a.occurs (build_normal_of_success hb))
    rw [final_bottom hb _ endcol] at g
    omega
  obtain ⟨p⟩ := prepare_word (build_success_legal hb) l
  have init : B = p.initial := Except.ok.inj (hb.symm.trans p.initial_build)
  subst B
  let n := build_normal_of_success p.initial_build
  have o := a.occurs n
  have d := a.at_bottom n
  have g := gap n d o
  rw [final_bottom p.initial_build n endcol] at g
  have first := lowered_path p.initial_build p.reduced_build endcol d g
  obtain ⟨r⟩ := p.root_geometry l
  have cr : r.rootNode.1.val = p.root.column := congrArg Ref.column r.root_ref
  have z : r.lower.1 = y := Fin.ext (r.lower_column.trans endcol.symm)
  have edge : Path (Frame.ofMountain p.initial) floorRow r.rootNode.1 y := by
    rw [← z]
    exact (Path.one (β:=(Frame.ofMountain p.initial).aboveHeight r.lower)
      ⟨r.lower,r.rootNode,rfl,rfl,r.lower_parent,rfl⟩).at_bottom n
  have g' := gap n edge o
  rw [final_bottom p.initial_build n endcol] at g'
  obtain ⟨u,w,cu,cw,rail⟩ := lowered_path p.initial_build p.reduced_build endcol edge g'
  have pos := Nat.zero_lt_succ N
  have run := p.expandDiagram_eq_spliceMountain l pos
  have out := Dynamics.next_diagram_run v.val (N+1)
  rw [e] at out
  have eq := Except.ok.inj (out.symm.trans run)
  have buildOut := Dynamics.diagram_build (Dynamics.next v.val (N+1))
  rw [eq] at buildOut
  let m := build_normal_of_success buildOut
  have pres : PreservesColumns p.reduced (p.spliceMountain l (N+1)) := by
    simpa only [p.physicalBlock_zero] using persists p l pos
  obtain ⟨k,b,ck,cb,h⟩ := lift_ground (k:=p.reduced.size) (fun i f => (pres i f).symm)
    (build_normal_of_success p.reduced_build) m (by rw [p.reduced_size_eq]; omega) first
  have strict : Desc (Dynamics.next v.val (N+1)) v.val :=
    .single ⟨by rw [e]; simp,N+1,rfl⟩
  refine ⟨⟨_,v.property.next (N+1)⟩,_,k,?_,buildOut,?_,ck.trans cx,
    reserve_of_chain (N+1) (boundary p) ?_ ?_⟩
  · rcases path.eq_or_desc with h'|h'
    · exact h' ▸ strict
    · exact strict.trans h'
  · intro i f
    exact (sh i (by omega)).trans
      ((build_changed_last_preserves_prefix p.initial_build p.reduced_build (by omega)).trans
      (pres i (by rw [p.reduced_size_eq]; omega)).symm)
  · exact ⟨k,b,rfl,by simpa [boundary,Splice.blockWidth] using cb,h⟩
  · exact fun _ hi => advance p l hi m (cu.trans cr) cw rail

end OmegaY.PTO.Helpers
#print axioms OmegaY.PTO.Helpers.supply
