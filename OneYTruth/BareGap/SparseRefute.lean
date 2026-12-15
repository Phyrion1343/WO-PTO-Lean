import OneYTruth.BareGap.SparseRead

/-! Reduction from global WO provability to refutation over the partial recursion theory. -/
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
variable {D : HeadClock.OldDef.Base} {c : Codes r}

open SetTree.Build.Relative
variable [LinearOrder O] [Nonempty N] [Nonempty R] [Nonempty O]
  (h : StepModel B (program c)) (a : Represents c)
include h a

theorem solution (L : Tower.HeadClass B A) (d e : O) (ne : d ≠ e)
    (full : ∀ x, SetTree.Build.L x ↔ ∃ y, (L.inside h.plain).j y = x) :
    Solution r (records (D:=source h.plain L) (L.inside h.plain) c d e) := by
  let D := source h.plain L
  let G : Aux.Copy D.H B A := L.inside h.plain
  refine ⟨readable_phase h d e L,on_old G full h a ne,?_,?_⟩
  · rintro p z ⟨i,l⟩
    exact on_block G full h a ne i p z l
  rintro p z (f|⟨i,f⟩)
  · obtain ⟨x,b⟩ := (first_iff (ofLex p).1).mp ((old_test G full a p z).mp f).1
    rw [b]
    exact old_inside _ _
  exact valid_inside ⟨i,((lookup G full h a ne i p z).mp f).1⟩

theorem fork : Bare.Placed (r+2) B.test B.sets ∨ Instance r B.test B.sets := by
  obtain ⟨D⟩ := h.arithmetic
  rcases dichotomy D with h'|⟨a,h'⟩
  · let L := Bare.Shell.classHead h.plain D
    let e := L.copy (L.height h.plain)
    let m := L.faithful (L.height h.plain)
    let w : Subtype L.M := ⟨_,L.omega⟩
    let d := Classical.arbitrary O
    obtain ⟨t,l⟩ := h.later ⟨fun _ => Classical.arbitrary N,fun _ => Classical.arbitrary R,
      fun _ => d⟩ d
    have full : ∀ x, SetTree.Build.L x ↔ ∃ y, (L.inside h.plain).j y = x := by
      intro x
      rw [← h'.class_eq]
      constructor
      · intro u
        have z : L.M x := u
        exact ⟨L.copy (L.height h.plain) ⟨x,z⟩,by simp [Tower.HeadClass.inside]⟩
      rintro ⟨y,rfl⟩
      exact ((L.copy (L.height h.plain)).symm y).property
    exact .inr ⟨source h.plain L,_,iso_vl e m w (SetTree.Build.Relative.constructible D),
      iso_ac e m w (head_choice D),iso_hc e m (head_hc D) (L.tag _),L.noEnum h.plain h',
      ⟨(L.inside h.plain).placement h.plain⟩,solution h a L d t l.ne full⟩
  exact .inl (Bare.Shell.bounded_case h.plain h' (by omega))


end OmegaY.PTO.Gap.Aux.Joint.Sparse
namespace OmegaY.PTO.Gap.Thin.Bare.Partial
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux


open Aux.Joint (lawful)
open Aux.Joint.Sparse
variable {r : ℕ} {c : Aux.Joint.Packed.Codes r}

theorem step_refute (e : Aux.Joint.Packed.Represents c) {Q : Declared.Order}
    (pr : proves (plus (r+2)) Q) :
    Refute (stepTheory (program c)) (Aux.target Q.full) := by
  apply Aux.complete
  intro B t a
  letI := (lawful (forget t)).order
  have h := normalized t
  have p : Placed (r+2) (lawful (forget t)).norm.test (lawful (forget t)).norm.sets :=
    (fork h e).elim id HeadClock.Segment.Assembly.realize
  have v : (lawful (forget t)).norm.valid (F.numbers (inductionOn (indexOf Q.full.index))) := by
    intro f
    rw [Frame.challenge _ h.n,Frame.agreement _ h.n Q h.truth f]
    exact p.back pr
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (((lawful (forget t)).valid _).mp v _)

theorem guarded {Q : Declared.Order} (pr : proves (plus (r+2)) Q) :
    ∃ S : Signature 0 (r+1) 3, Refute (stepTheory S) (Aux.target Q.full) := by
  obtain ⟨c,e⟩ := Aux.Joint.Packed.codes r
  exact ⟨_,step_refute e pr⟩

#print axioms guarded
end OmegaY.PTO.Gap.Thin.Bare.Partial
