import OneYTruth.OmegaPTO.RowBoundary

/-! Applying the landing and graft operations to the literal output of
the [1] expansion. Everything below the chosen cut survives as a path
to the new boundary. The old role in column x stays available as well. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr Desc next)

variable {A B : Mountain} {β : Row} {N last : Nat} {front : List Nat} {s t : Expr}
local notation "F" => Frame.ofMountain A
local notation "G" => Frame.ofMountain B
variable {x y c : Fin (Frame.ofMountain A).width} {p u : (Frame.ofMountain A).Node}

theorem copied_front (v : t.val = front ++ [N]) (prep : Preparation front N) (pos : 1 < N)
    (hb : build (next t 1).val = .ok B) :
    ∃ j : Fin (G).width, j.val = front.length ∧
      (G).value (bottom (build_normal_of_success hb) j) = N - 1 ∧
      ∀ i, i < front.length → prep.reduced[i]? = B[i]? := by
  have run := Dynamics.next_run t 1
  rw [v] at run
  obtain ⟨tail,eq⟩ := prep.decremented_prefix_of_expand pos (by decide) run
  have hb' := hb
  rw [← eq,List.append_assoc] at hb'
  have core := prep.reduced_build
  obtain ⟨j,hj⟩ := last_col core
  have lt : front.length < B.size := by
    rw [build_size hb',List.length_append]
    simp
  let z : Fin (G).width := ⟨front.length,lt⟩
  refine ⟨z,rfl,?_,fun i hi => build_common_prefix core hb' hi⟩
  have share : Shared prep.reduced B (front ++ [N-1]).length := by
    intro i hi
    have hb'' := hb
    rw [← eq] at hb''
    have hr : build ((front ++ [N-1]) ++ []) = .ok prep.reduced := by simpa using core
    exact build_common_prefix hr hb'' hi
  obtain ⟨w,tw⟩ := share.twin (b := bottom (build_normal_of_success core) j)
    (show j.val < (front ++ [N-1]).length by simp [hj])
  have ew : bottom (build_normal_of_success hb) z = w := by
    apply Executable.ref_injective
    rw [tw.addr]
    change Ref.mk front.length 1 = Ref.mk j.val 1
    rw [hj]
  rw [ew,tw.value,final_bottom core _ hj]

theorem copy_lower (ha : build (front ++ [last]) = .ok A)
    (ey : y.val = front.length) (b : Path F (Row.bump 1 0) x y)
    (v : t.val = front ++ [N]) (prep : Preparation front N) (pos : 1 < N)
    (l : N ≤ (F).value (bottom (build_normal_of_success ha) x))
    (hb : build (next t 1).val = .ok B) :
    let n := build_normal_of_success ha
    let m := build_normal_of_success hb
    ∃ j : Fin (G).width, j.val = front.length ∧
      Lower A B n m x j ((F).value (bottom n x) - N + 1) := by
  obtain ⟨j,hj,val,shared⟩ := copied_front v prep pos hb
  refine ⟨j,hj,lower_of_path ha hb ?_ (ey.trans hj.symm) b (by omega)⟩
  intro i hi
  have ip := hi.trans_eq hj
  exact (build_changed_last_preserves_prefix ha prep.reduced_build ip).trans (shared i ip)

/-- Landing and copying, as a single operation on standard words. -/
theorem copy_landing (g : Dynamics.Generated s) (es : s.val = front ++ [last])
    (ha : build (front ++ [last]) = .ok A) (ey : y.val = front.length)
    (h : Path F β c x) (b : Path F (Row.bump 1 0) x y) :
    let n := build_normal_of_success ha
    ∃ (p u : (F).Node) (N : Nat) (t : Expr) (prep : Preparation front N)
      (B : Mountain) (hb : build (next t 1).val = .ok B) (j : Fin (Frame.ofMountain B).width),
      p.1 = c ∧ u.1 = x ∧ Segment F β p u ∧
      N = (F).value (bottom n x) - (F).value u + (F).value p + 1 ∧
      1 < N ∧ N ≤ (F).value (bottom n x) ∧ (F).value (bottom n x) < last ∧
      t.val = front ++ [N] ∧ Desc t s ∧ Dynamics.Generated t ∧
      prep.root = ref p ∧ prep.rootCell = (F).cell p ∧ prep.lastTop.row = β ∧
      prep.lastTop.value = 1 ∧ Desc (next t 1) s ∧ Dynamics.Generated (next t 1) ∧
      j.val = front.length ∧
      Lower A B n (build_normal_of_success hb) x j ((F).value (bottom n x) - N + 1) ∧
      (F).value u = ((F).value (bottom n x) - N + 1) + (F).value p ∧
      ∀ α a, α < β → Path F α a x →
        ∃ r : Fin (Frame.ofMountain B).width, r.val = a.val ∧ Path (Frame.ofMountain B) α r j := by
  let n := build_normal_of_success ha
  obtain ⟨p,u,k,t,prep,cp,cu,seg,e,pos,l,d,v,ts,root,cell,row,one⟩ :=
    internal_landing ha ey h b es
  obtain ⟨B,hb⟩ := (build_succeeds_iff_legal _).mpr (next t 1).property
  obtain ⟨j,hj,lower⟩ := copy_lower ha ey b v prep pos l hb
  obtain ⟨seed,path⟩ := g
  have gen : Dynamics.Generated t := ⟨seed,path.trans (Dynamics.Path.of_desc ts)⟩
  have step : Dynamics.Step (next t 1) t := ⟨by simp [v],1,rfl⟩
  have val := (target_size ha n ey cu seg b).2.2.2
  rw [← e] at val
  have eq : (F).value u = ((F).value (bottom n x) - k + 1) + (F).value p := by omega
  have r := n.real_positive p seg.parent.real
  exact ⟨p,u,k,t,prep,B,hb,j,cp,cu,seg,e,pos,l,d,v,ts,gen,root,cell,row,one,
    (Relation.TransGen.single step).trans ts,gen.next 1,hj,lower,eq,
    fun _ _ lt path => lower.preserve_path cu seg (by omega) path lt⟩

end OmegaY.PTO

#print axioms OmegaY.PTO.copy_landing

