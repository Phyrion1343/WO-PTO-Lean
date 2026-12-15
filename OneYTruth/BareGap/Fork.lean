import OneYTruth.BareGap.Quotient
import OneYTruth.BareGap.First

/-! Obtain a readable name model from the particular finite signature. The alternative case supplies the desired placement directly. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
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

def Instance (r : ℕ) (W : ℕ → N → N → Prop) (Y : (N → Prop) → Prop) :=
  ∃ (D : HeadClock.OldDef.Base) (R : NameEval.Schedule.History 0 D),
    Constructible Truth.checks (part D.V) ∧ Graph.Choice (part D.V) ∧ Graph.HC (part D.V) ∧
    (¬∃ f, Graph.Surj D.V f D.H.omega D.H.height) ∧
    Nonempty (RankTransfer.Placement D.H W Y) ∧ Solution r R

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

#print axioms fork
end Packed
end OmegaY.PTO.Gap.Aux.Joint
