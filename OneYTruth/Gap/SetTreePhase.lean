import OneYTruth.Gap.HeadStage
import OneYTruth.Gap.BoundedSep

/-!
# A first-order recursion interface for the second case of §8

The history is a relation with a bounded uniform definition. Modules
implementing the interface may use an ordinary set of ordered pairs
for that history.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Function OneY.PairPTO.ACA.Second Reduct Uniform BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
  {k : ℕ} {H : HeadData V}

structure TermPhase (H : HeadData V) (Γ : Set (X → U)) (i : X → Phase H k) : Prop where
  lead : Term Γ (fun x => (ofLex (ofLex (i x)).1).1.val)
  ords : ∀ j, Term Γ (fun x => (obj H (ofLex (ofLex (ofLex (i x)).1).2 j)).val)
  depth : Term Γ (fun x => (ofLex (ofLex (i x)).2).1.val)
  slot : Term Γ (fun x => (ofLex (ofLex (i x)).2).2.val)

def ReadsPhase (H : HeadData V) (Γ : Set (X → U)) (g : X → Phase H k → Old V → Prop) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
    ∀ {i : Y → Phase H k} {z : Y → Old V}, TermPhase H Δ i → Term Δ (fun y => (z y).val) →
      Def V Δ (fun y => g (π y) (i y) (z y))

def StepPhase (H : HeadData V)
    (F : Phase H k → Old V → (Phase H k → Old V → Prop) → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {i : X → Phase H k} {z : X → Old V}
    {g : X → Phase H k → Old V → Prop}, TermPhase H Γ i →
      Term Γ (fun x => (z x).val) → ReadsPhase H Γ g → Def V Γ (fun x => F (i x) (z x) (g x))

def SolvesPhase (H : HeadData V) (k : ℕ) :=
  letI := numOrder H
  ∀ F : Phase H k → Old V → (Phase H k → Old V → Prop) → Prop, StepPhase H F →
    ∃ R : Phase H k → Old V → Prop, ReadsPhase H (X := Unit) ∅ (fun _ => R) ∧
      ∀ i z, R i z ↔ F i z (prev R i)

theorem TermPhase.comp {i : X → Phase H k} (e : TermPhase H Γ i) (π : Y → X)
    (m : ∀ t ∈ Γ, Term Δ (t ∘ π)) : TermPhase H Δ (i ∘ π) :=
  ⟨e.lead.comp π m,fun j => (e.ords j).comp π m,e.depth.comp π m,e.slot.comp π m⟩

theorem TermPhase.const (Γ : Set (X → U)) (i : Phase H k) :
    TermPhase H Γ (fun _ => i) :=
  ⟨.const _,fun _ => .const _,.const _,.const _⟩

theorem TermPhase.fst {i : X → Phase H k} (e : TermPhase H Γ i) (c : Y → U) :
    TermPhase H (up Γ c) (fun z => i z.1) :=
  ⟨e.lead.fst c,fun j => (e.ords j).fst c,e.depth.fst c,e.slot.fst c⟩


end OmegaY.PTO.Gap.Thin.HeadClock
