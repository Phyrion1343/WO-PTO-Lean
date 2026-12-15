import OneYTruth.BareGap.Transport

/-! Internal induction on the actual decoder fibre, with an arbitrary admissible predicate. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}

namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}


open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin Second Calibration

theorem fixed (h : Transfer standard W P) (R : RawModel W) {m : ℕ}
    {K : Ledger R.M d (d+m+1)} (p : Start K) :
    Descent.OnDomain W (Ad R.M) (Bare.domainCode (d+1) m) (Bare.orderCode (d+1)) := by
  obtain ⟨wi,widthN,wa,wb,_⟩ := h.unary (Standard.width_pr d m)
  obtain ⟨si,stateN,sa,sb,_⟩ := h.unary (Codes.table_pr (d+1))
  obtain ⟨ri,rootN,ra,rb,_⟩ := h.unary (Codes.root_pr (d+1))
  obtain ⟨di,digitN,da,db,_⟩ := h.unary (Codes.digit_pr (d+1))
  obtain ⟨ui,ua⟩ := h.pr (Codes.sub_pr (d+1))
  obtain ⟨ci,ca⟩ := h.pr (Codes.child_pr (d+1))
  obtain ⟨mi,ma⟩ := h.names _ (Standard.mark_re d m)
  obtain ⟨ti,ta⟩ := h.names _ (Standard.work_re d)
  choose ei ea using fun i => h.pr (Standard.edge_pr d m i)
  let L : Names (d+m) := ⟨wi,mi,ei,ti,roundIndex (d+1),si,ri,ci,ui,
    indexOf (Bare.fibreCode (d+1) m)⟩
  let I : View L RawModel.standardModel :=
    ⟨(Standard.board d m).width,(Codes.machine (d+1)).state,Codes.root (d+1),wa,sa,ra⟩
  let J : View L R := ⟨widthN,stateN,rootN,wb,sb,rb⟩
  have b := board_eq (d := d) (m := m) I rfl ma ea ta
  have e : standard L.step = Codes.step (d+1) := standard_round _
  have rules : I.board.Rules RawModel.standardModel.M d (standard L.step) := by
    rw [b,e]
    exact Standard.rules _ _
  obtain ⟨t,g⟩ := move J h I rules (enter_standard I b rfl rfl ua ca rfl e)
  obtain ⟨A,a,u,c,l,v⟩ := h.tree (Codes.tree (d+1)) standard_less R.less
    (Bare.order_eq (Nat.succ_pos d)) ua ca ra rb da db
  have graph : Fibre.Graph A R.M J.state (W L.step) := by
    constructor
    · rw [l]
      exact fn_of R rb
    · rw [u]
      exact R.relation _
    · rw [c]
      exact R.relation _
    · rw [v]
      exact fn_of R db
    · rw [a]
      exact R.relation _
    · exact fn_of R sb
    · rw [c]
      exact fun {_ _} b => g.2 _ _ b
  have cut : Ad R.M (Descent.inside W (Bare.domainCode (d+1) m)) :=
    R.relation L.dom R.M.ident R.M.ident
  unfold Descent.OnDomain
  rw [← a]
  apply Fibre.induction graph (isInternal J) t p cut
  rw [u,l]
  intro n x sub dom
  have q := g.1 n x sub dom
  exact ⟨q.1,q.2,t.shape _ q.1⟩

#print axioms fixed
end Syntax

end OneY.PairPTO.ACA.Geo.Mixed
