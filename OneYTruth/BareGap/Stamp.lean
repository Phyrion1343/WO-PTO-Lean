import OneYTruth.BareGap.Stable
import OneYTruth.BareGap.EarlyCode

/-! Projection of the two clock coordinates. Only the second coordinate has to fit in the auxiliary order. -/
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

structure Represents (c : Codes r) : Prop where
  first : Script.Timed early c.early
  block (i : Fin (r+1)) : Script.Timed (active (i.val+1)) (c.active i)
  body : Script.Timed (process 0) c.step

theorem codes (r : ℕ) : ∃ c : Codes r, Represents c := by
  obtain ⟨q,l⟩ := Script.timed early_def
  choose p h using fun i : Fin (r+1) => Script.timed (active_def (i.val+1))
  obtain ⟨f,t⟩ := Script.timed (elementary 0)
  exact ⟨⟨q,p,f⟩,l,h,t⟩

variable (G : Aux.Copy D.H B A) (L : ∀ x, SetTree.Build.L x ↔ ∃ y, G.j y = x)

noncomputable def stamp (p : At 0 D) : Keys 1 (SetTree.Obj A) := G.j ∘ mark D p

theorem distinct : Injective (stamp G) :=
  fun _ _ h => mark_injective D (funext fun j => G.injective (congrFun h j))

theorem first_key (p q : At 0 D) :
    stamp G p 0 = stamp G q 0 ↔ lead p = lead q := by
  letI := numOrder D.H
  have f := (HeadClock.strict D.H (zero D.H)).comp (cast_strict D.H)
  exact G.injective.eq_iff.trans ((obj_inj D.H).eq_iff.trans f.injective.eq_iff)

theorem order (p q : At 0 D) :
    letI := numOrder D.H
    earlier (stamp G p) (stamp G q) ↔ p < q := by
  letI := numOrder D.H
  let u := tick D.H (k:=1) id ∘ compressed (k:=0) D.H
  have f : StrictMono u := (tick_strict D.H strictMono_id).comp (compressed_strict D.H)
  rw [← f.lt_iff_lt]
  have eq (i) : stamp G p i = stamp G q i ↔ ofLex (u p) i = ofLex (u q) i :=
    G.injective.eq_iff.trans (obj_inj D.H).eq_iff
  have lt (i) : SetTree.mem (stamp G p i) (stamp G q i) ↔ ofLex (u p) i < ofLex (u q) i :=
    G.faithful _ _
  rw [earlier,lt,lt,eq]
  constructor
  · rintro (l|⟨e,l⟩)
    · exact ⟨0,fun i t => (Fin.not_lt_zero i t).elim,l⟩
    exact ⟨1,fun i t => by fin_cases i; exact e; exact (lt_irrefl _ t).elim,l⟩
  rintro ⟨i,t,b⟩
  fin_cases i
  · exact .inl b
  exact .inr ⟨t 0 (by decide),b⟩

noncomputable def triple (p : At 0 D) (z : OldDef.Obj D) : Vec (SetTree.Obj A) :=
  ![stamp G p 0,stamp G p 1,G.j z]

theorem eta2 {Z : Type} (v : Keys 1 Z) : ![v 0,v 1] = v := by
  funext j; fin_cases j <;> rfl

include L
theorem old_test (a : Represents c) (p : At 0 D) (z : OldDef.Obj D) :
    flat A c.early (toLex (stamp G p)) (G.j z) ↔ early D p z (fun _ _ => False) :=
  a.first (ρ:=id) (J:=fun _ _ => False) G.injective G.faithful L (distinct G) p z

theorem active_test (a : Represents c) (i : Fin (r+1)) (p : At 0 D) (z : OldDef.Obj D) :
    flat A (c.active i) (toLex (stamp G p)) (G.j z) ↔ lead p = NameEval.Schedule.Blocks.digit D (i.val+1) :=
  a.block i (ρ:=id) (J:=fun _ _ => False) G.injective G.faithful L (distinct G) p z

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

#print axioms lookup
end Packed
end OmegaY.PTO.Gap.Aux.Joint
