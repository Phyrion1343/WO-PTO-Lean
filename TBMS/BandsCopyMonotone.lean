import TBMS.BandsNativeSuccessor

/-! Equal copied coefficients across a range of bands fix the donor value.
If the range starts below the native copying threshold, equality also fixes
the terminal value and keeps the whole range below the threshold. -/
namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS

noncomputable section

private theorem root_value_lt {q : BMSArray} {j r n : Nat}
    (e : isAncestor q j r n = true) : value q j r < value q j n := by
  obtain ⟨a,b,ea,eb,less⟩ := ancestor_entries_lt e
  simpa [value,ea,eb] using less

private theorem forest_copy_mono {q : BMSArray} {b r n d w lo hi : Nat}
    (edge : parent b q n = some r) (lt : lo < hi) (unit : ∀ j, UnitRow q j)
    (pos : 0 < w) (δ : Nat → Nat)
    (on : ∀ j, Active q b r j d → δ j = (value q j n - value q j r) * w)
    (off : ∀ j, ¬ Active q b r j d → δ j = 0) :
    value q hi d + δ hi ≤ value q lo d + δ lo ∧
    (value q hi d + δ hi = value q lo d + δ lo →
      value q hi d = value q lo d ∧ (Active q b r lo d →
        Active q b r hi d ∧ value q hi n = value q lo n)) := by
  have donor := value_antitone lt (unit lo) (unit hi) d
  have below {j : Nat} (h : Active q b r j d) : isAncestor q j r n = true :=
    isAncestor_of_lt_row h.1 (direct_parent_isAncestor edge)
  have maskle : δ hi ≤ δ lo := by
    by_cases high : Active q b r hi d
    · rw [on hi high,on lo (active_lower lt high)]
      exact Nat.mul_le_mul_right w (difference_antitone lt (unit lo) (unit hi) (below high))
    · rw [off hi high]
      exact Nat.zero_le _
  refine ⟨Nat.add_le_add donor maskle,?_⟩
  intro eqn
  have sameDonor : value q hi d = value q lo d := by omega
  have sameMask : δ hi = δ lo := by omega
  refine ⟨sameDonor,?_⟩
  intro low
  have strictLo := root_value_lt (below low)
  have high : Active q b r hi d := by
    by_contra no
    rw [off hi no,on lo low] at sameMask
    have := Nat.mul_pos (Nat.sub_pos_of_lt strictLo) pos
    omega
  have rootEq : value q hi r = value q lo r := by
    rcases high.2 with eq | anc
    · exact eq ▸ sameDonor
    · exact ancestor_value_eq_of_value_eq lt (unit lo) (unit hi) sameDonor anc
  rw [on hi high,on lo low] at sameMask
  have offsetEq := Nat.eq_of_mul_eq_mul_right pos sameMask
  have strictHi := root_value_lt (below high)
  exact ⟨high,by omega⟩

theorem NativeSuccessorSpec.copy_profile_mono {M : HeightModel} {adm : Admissible M}
    {pre : Expr} {c : Column} {v : Nat} (spec : NativeSuccessorSpec M adm pre c v)
    (heads : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, Admitted M d.entries)
    (unit : ∀ j, UnitRow (sourceMatrix M (pre.snoc (c.snoc v one))) j)
    (i : Nat) (hi : i < pre.columns.length - spec.data.root)
    (w : Nat) (hw : 0 < w) (lo up : Fin (endpoints M (pre.snoc (c.snoc v one))).card)
    (lt : lo.val < up.val) :
    let D := pre.columns[spec.data.root + i]'(by omega)
    let cut := wordHeight M (spec.cuts i)
    let time := fun (j : Fin (endpoints M (pre.snoc (c.snoc v one))).card) =>
      (starts (endpoints M (pre.snoc (c.snoc v one))))[j.val]'(by simp)
    let new := fun j => profile M (copyColumn D spec.data.offset (spec.cuts i) w).entries (time j)
    new up ≤ new lo ∧ (new up = new lo →
      profile M D.entries (time up) = profile M D.entries (time lo) ∧
        (time lo < cut → time up < cut ∧
          profile M (c.snoc v one).entries (time up) = profile M (c.snoc v one).entries (time lo))) := by
  intro D cut time new
  let L := c.snoc v one
  let x := pre.snoc L
  let q := sourceMatrix M x
  let r := spec.data.root
  let n := pre.columns.length
  let d := r+i
  have cols : x.columns = pre.columns ++ [L] := rfl
  have hn : n < x.columns.length := by simp [cols,n]
  have hd : d < pre.columns.length := by change spec.data.root + i < _; omega
  have hr : r < pre.columns.length := spec.root_lt
  have atD : x.columns[d]'(hd.trans hn) = D := List.getElem_append_left hd
  have atR : x.columns[r]'(hr.trans hn) = pre.columns[r] := List.getElem_append_left hr
  have atL : x.columns[n] = L := by simp [cols,n]
  have ad := heads D (atD ▸ List.getElem_mem (hd.trans hn))
  have valD (j : Fin (endpoints M x).card) : value q j d = profile M D.entries (time j) := by
    rw [show value q j d = _ from source_value M x d j (hd.trans hn) j.isLt,atD]
  have valR (j : Fin (endpoints M x).card) :
      value q j r = profile M pre.columns[r].entries (time j) := by
    rw [show value q j r = _ from source_value M x r j (hr.trans hn) j.isLt,atR]
  have valL (j : Fin (endpoints M x).card) : value q j n = profile M L.entries (time j) := by
    rw [show value q j n = _ from source_value M x n j hn j.isLt,atL]
  have active (j : Fin (endpoints M x).card) : time j < cut ↔ Active q spec.bad r j d :=
    spec.active i hi j j.isLt
  classical
  let δ := fun k => if Active q spec.bad r k d then (value q k n - value q k r)*w else 0
  have formula (j : Fin (endpoints M x).card) : new j = value q j d + δ j := by
    change profile M _ (time j) = _
    rw [profile_copyColumn M D _ _ w ad spec.offset_admitted (spec.cut_admitted i),valD]
    by_cases yes : time j < cut
    · have a := (active j).mp yes
      have de := spec.delta j j.isLt a.1
      simp only [show wordHeight M (spec.cuts i) = cut from rfl,if_pos yes,δ,if_pos a,
        valR,valL]
      exact congrArg (fun k => profile M D.entries (time j) + k * w) de
    · have no : ¬ Active q spec.bad r j d := (active j).not.mp yes
      simp only [δ,show wordHeight M (spec.cuts i) = cut from rfl,if_neg yes,if_neg no]
  have result := forest_copy_mono (q := q) (d := d) spec.rootEdge lt unit hw δ
    (fun j hj => if_pos hj) (fun j hj => if_neg hj)
  rw [formula,formula]
  refine ⟨result.1,?_⟩
  intro eqn
  obtain ⟨donor,keep⟩ := result.2 eqn
  refine ⟨(valD up).symm.trans (donor.trans (valD lo)),?_⟩
  intro yes
  obtain ⟨a,terminal⟩ := keep ((active lo).mp yes)
  exact ⟨(active up).mpr a,(valL up).symm.trans (terminal.trans (valL lo))⟩

end
end TBMS.Bands
