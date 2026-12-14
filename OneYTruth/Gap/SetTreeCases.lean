import OneYTruth.Gap.SetTreeSolution
import OneYTruth.Gap.HistBound
import OneYTruth.Gap.ScriptSolution
import OneYTruth.Gap.AuxClassCopy
import OneYTruth.Gap.AuxNoEnum
import OneYTruth.Gap.Comparison

/-! Assembling the two backgrounds for the uniform auxiliary script. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct Uniform HeadClock HeadClock.OldDef HeadClock.OldDef.Hist
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open SetTree.Build.Relative

variable {K : ℕ} {N R O : Type} {F : Body K}

def Solved (F : Body K) (B : Base) :=
  letI := numOrder B.H
  ∃ R : At K B → Obj B → Prop, ReadsPhase B.H (X:=Unit) ∅ (fun _ => R) ∧
    ∀ i z, R i z ↔ F B i z (prev R i)

def Promotes (F : Body K) :=
  ∀ {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} (B : Base),
    Constructible Truth.checks (part B.V) → Graph.Choice (part B.V) → Graph.HC (part B.V) →
    (¬∃ f, Graph.Surj B.V f B.H.omega B.H.height) → RankTransfer.Placement B.H W D →
    Solved F B → ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true K V),
      Nonempty (RankTransfer.Placement M.toHeadData W D)

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame (K+1) 2 1 N R O} {D : SetTree.Arithmetic C.test C.sets}
  {q : Form (K+1)}


omit [Nonempty N] [Nonempty R] in
theorem hc_formula (g : Good C (laws q)) : Class (B:=C) (@HC _ _ _ D) :=
  fun v => arithmetic g (hc_property v)

noncomputable def classHead (g : Good C (laws q)) (D : SetTree.Arithmetic C.test C.sets) :
    Tower.HeadClass C D where
  M := HC
  formula := hc_formula g
  trans _ u _ t := u.down t
  omega := omega_hc D
  model := head D

theorem classRange (g : Good C (laws q)) (h : Tall D) :
    let L := classHead g D
    ∀ x, SetTree.Build.L x ↔ ∃ y, (L.inside g).j y = x := by
  intro L x
  rw [← h.class_eq]
  constructor
  · intro t
    have z : L.M x := t
    exact ⟨L.copy (L.height g) ⟨x,z⟩,by simp [Tower.HeadClass.inside]⟩
  rintro ⟨y,rfl⟩
  exact ((L.copy (L.height g)).symm y).property

theorem classPromote (g : Good C (laws q)) (h : Tall D) (u : Promotes F)
    (s : Solved F ⟨_,_,(classHead g D).head g⟩) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true K V),
      Nonempty (RankTransfer.Placement M.toHeadData C.test C.sets) := by
  let L := classHead g D
  let e := L.copy (L.height g)
  let m := L.faithful (L.height g)
  let w : Subtype L.M := ⟨_,L.omega⟩
  exact u ⟨_,_,L.head g⟩ (iso_vl e m w (constructible D))
    (iso_ac e m w (head_choice D)) (iso_hc e m (head_hc D) (L.tag _))
    (L.noEnum g h) ((L.inside g).placement g) s

noncomputable def secondCopy (g : Good C (laws q)) {a b : SetTree.Obj D}
    (p : SecondCase.Data a b) : Copy p.head C D where
  j x := x.val.val
  injective := fun _ _ e => Subtype.ext (Subtype.ext e)
  faithful _ _ := Iff.rfl
  down z y l := ⟨SecondCase.copy _ _ ⟨z,HC.down y.property l⟩,rfl⟩
  omega := rfl
  range := by
    have e : Set.range (fun x : Old (SecondCase.rel a b) => x.val.val) = {x | HC x} := by
      ext x
      exact ⟨fun ⟨y,r⟩ => r ▸ y.property,fun t => ⟨SecondCase.copy _ _ ⟨x,t⟩,rfl⟩⟩
    rw [e]
    intro X Γ f v
    exact hc_formula (D := D) g v

theorem secondPromote (g : Good C (laws q)) {a : SetTree.Obj D} (h : First a)
    (v : Elementary F) (u : Promotes F) :
    ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Thin.Model true K V),
      Nonempty (RankTransfer.Placement M.toHeadData C.test C.sets) := by
  obtain ⟨b,l,e,_⟩ := h.boundary
  let p : SecondCase.Data a b := ⟨h,l,e⟩
  let B : Base := ⟨_,_,p.head⟩
  exact u B (SecondCase.Data.vl a b) (SecondCase.Data.choice a b)
    (SecondCase.Data.hc a b) p.no ((secondCopy g p).placement g) (p.solves K (F B) (v.step B))

#print axioms classPromote
#print axioms secondPromote

end OmegaY.PTO.Gap.Aux.Script
