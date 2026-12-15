import OneYTruth.BareGap.Merge

/-! The union of the finitely many stored predicates is readable in the old extension. -/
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
variable {D : Base} {c : Codes r}

open Script
theorem wrapped {k : ℕ} (G : Aux.Copy D.H B A) (u : Fin k → OldDef.Obj D) (z : OldDef.Obj D) :
    G.j (bundle D u z) = wrap (G.j ∘ u) (G.j z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bundle,wrap,G.pair (NameCode.pair_spec _ _ _),ih]
    rfl

noncomputable abbrev source [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    (g : Plain B) (L : Tower.HeadClass B A) : Base := ⟨_,L.rel g,L.head g⟩

theorem readable_phase [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
    (g : StepModel B (program c)) (d e : O) (L : Tower.HeadClass B A) :
    ReadsPhase (L.head g.plain) (X:=Unit) ∅
      (fun _ => records (D:=source g.plain L) (L.inside g.plain) c d e) := by
  let D := source g.plain L
  let G : Aux.Copy D.H B A := L.inside g.plain
  obtain ⟨y,h⟩ := asClass (A:=A) g d e
  have im (z : OldDef.Obj D) : z.val = Sum.inl (G.j z) :=
    congrArg Subtype.val ((L.copy _).apply_symm_apply z).symm
  have atKey (i : At 0 D) (z : OldDef.Obj D) :
      Mem D.V (bundle D (mark D i) z).val y ↔ records G c d e i z := by
    rw [im,wrapped G]
    have v := h (stamp G i 0) (stamp G i 1) (G.j z)
    unfold merged at v
    rw [eta2] at v
    exact v
  intro X Γ π m i z a b
  let f := fun u : OldDef.Obj D => u.val
  have u : BoundedDef.Def D.V (BoundedDef.up Γ f) (fun x =>
      bundle D (mark D (i x.1)) (z x.1) = x.2 ∧ Mem D.V x.2.val y) :=
    (bundle_def (B:=D) (a.fst f) (b.fst f) (BoundedDef.Term.snd Γ f)).and
      (BoundedDef.Def.mem (BoundedDef.Term.snd Γ f) (BoundedDef.Term.const y))
  refine (u.ex (BoundedDef.olds D.H)).congr fun x => Iff.trans ?_ (atKey (i x) (z x))
  exact ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

#print axioms readable_phase
end Packed
end OmegaY.PTO.Gap.Aux.Joint
