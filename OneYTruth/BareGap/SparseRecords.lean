import OneYTruth.BareGap.SparseStable

/-! Project the two coordinates and retrieve the history of each block under the partial recursion scheme. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Packed
open Thin Reduct Uniform HeadClock HeadClock.OldDef HeadClock.OldDef.Hist
open HeadClock.NameEval.Schedule HeadClock.NameEval.Schedule.Blocks
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {D : Base} {c : Codes r}


variable (G : Aux.Copy D.H B A) (L : ∀ x, SetTree.Build.L x ↔ ∃ y, G.j y = x)
include L
variable [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O]
  (h : StepModel B (program c)) (a : Represents c) {d e : O} (ne : d ≠ e)
include h a ne

theorem lookup (i : Fin (r+1)) (p : At 0 D) (z : OldDef.Obj D) :
    hit B i d e (triple G p z) ↔ lead p = NameEval.Schedule.Blocks.digit D (i.val+1) ∧
      process 0 D p z (fun q x =>
        history B i d e (stamp G p) (flat A c.early) (toLex (stamp G q)) (G.j x)) := by
  rw [unfolds h ne,compute]
  change flat A _ (toLex ![stamp G p 0, stamp G p 1]) (G.j z) ∧
    c.step.eval SetTree.mem id
      (history B i d e ![stamp G p 0,stamp G p 1] (flat A c.early))
      (fun _ => G.j z) (Script.addr ![stamp G p 0,stamp G p 1]) ↔ _
  rw [eta2,active_test G L a]
  exact and_congr Iff.rfl (a.body (ρ:=id) (J:=history B i d e (stamp G p) (flat A c.early))
    G.injective G.faithful L (distinct G) p z)



theorem retrieve (i : Fin (r+1)) (p : At 0 D) (act : lead p = NameEval.Schedule.Blocks.digit D (i.val+1)) :
    letI := numOrder D.H
    (fun q x => history B i d e (stamp G p) (flat A c.early) (toLex (stamp G q)) (G.j x)) =
      prev (records G c d e) p := by
  letI := numOrder D.H
  funext q x
  apply propext
  unfold history prev
  rw [ofLex_toLex,order]
  refine and_congr_right fun t => ?_
  constructor
  · rintro (⟨_,v⟩|y|⟨j,_,v⟩)
    · exact .inr ⟨i,v⟩
    · exact .inl y
    exact .inr ⟨j,v⟩
  rintro (y|⟨j,v⟩)
  · exact .inr (.inl y)
  have s := ((lookup G L h a ne j q x).mp v).1
  have u := lead_mono D t.le
  rw [s,act,(digits_strict D).le_iff_le] at u
  rcases (show j ≤ i by omega).lt_or_eq with k|k
  · exact .inr (.inr ⟨j,k,v⟩)
  subst j
  exact .inl ⟨(first_key G q p).mpr (s.trans act.symm),v⟩

theorem on_old (p : At 0 D) (z : OldDef.Obj D) (act : lead p = zNum D.H) :
    records G c d e p z ↔ early D p z (fun _ _ => False) := by
  letI := numOrder D.H
  rw [records,old_test G L a]
  refine or_iff_left ?_
  rintro ⟨i,v⟩
  have b : NameEval.Schedule.Blocks.digit D 0 = NameEval.Schedule.Blocks.digit D (i.val+1) :=
    act.symm.trans ((lookup G L h a ne i p z).mp v).1
  have eq := (digits_strict D).injective b
  omega

theorem on_block (i : Fin (r+1)) (p : At 0 D) (z : OldDef.Obj D)
    (act : lead p = NameEval.Schedule.Blocks.digit D (i.val+1)) :
    letI := numOrder D.H
    records G c d e p z ↔ process 0 D p z (prev (records G c d e) p) := by
  letI := numOrder D.H
  have v := lookup G L h a ne i p z
  rw [retrieve G L h a ne i p act,and_iff_right act] at v
  refine Iff.trans ?_ v
  constructor
  · rintro (u|⟨j,u⟩)
    · have y := (old_test G L a _ _).mp u
      have b : NameEval.Schedule.Blocks.digit D 0 = NameEval.Schedule.Blocks.digit D (i.val+1) :=
        y.1.symm.trans act
      exact ((Nat.succ_ne_zero _) ((digits_strict D).injective b).symm).elim
    have m := (digits_strict D).injective (act.symm.trans ((lookup G L h a ne j p z).mp u).1)
    have eq : i = j := Fin.ext (Nat.succ.inj m)
    exact eq.symm ▸ u
  exact fun u => .inr ⟨i,u⟩

end OmegaY.PTO.Gap.Aux.Joint.Sparse
