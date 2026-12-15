import OneYTruth.BareGap.Access

/-! Collect the open history and its domain separately. Only existing ground histories contribute rows. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

open Levels Levels.History
variable (C : Coding H P)
def Logged (P : ℕ → W → W → Prop) (x : W) :=
  ∃ i g a, Runs P i g a ∧ Mem P x g

theorem log_read : C.Unary (Logged P) := by
  refine Coding.Unary.old ?_
  intro X Γ u d
  refine Coding.Computed.ex (C:=C) (P:=fun x i => ∃ g a, Runs P i g a ∧ Mem P (u x) g) ?_
  refine Coding.Computed.ex (C:=C)
    (P:=fun (z : X × Old V) g => ∃ a, Runs P (C.read z.2) g a ∧ Mem P (u z.1) g) ?_
  refine Coding.Computed.ex (C:=C)
    (P:=fun (z : (X × Old V) × Old V) a =>
      Runs P (C.read z.1.2) (C.read z.2) a ∧ Mem P (u z.1.1) (C.read z.2)) ?_
  let v := fun i : Old V => i.val
  let i := Coding.Computed.new C Γ
  let g := Coding.Computed.new C (up Γ v)
  let a := Coding.Computed.new C (up (up Γ v) v)
  exact (((i.fst v).fst v).runs (g.fst v) a).and
    ((((d.fst v).fst v).fst v).mem (g.fst v))

theorem ord_read : C.Unary (Head.Ord P) := by
  refine Coding.Unary.old ?_
  intro X Γ u d
  exact d.ord

theorem all_read : C.Unary (fun _ => True) := (constant H True)

def cap := (classObj (C:=C) (ord_read C)).choose
def log := (classObj (C:=C) (log_read C)).choose
def whole := (classObj (C:=C) (all_read C)).choose

theorem below_cap (x : Space C) :
    mem x (cap C) ↔ ∃ y, Head.Ord P y ∧ x = .inl y := (classObj (C:=C) (ord_read C)).choose_spec _
theorem in_log (x : Space C) :
    mem x (log C) ↔ ∃ y, Logged P y ∧ x = .inl y := (classObj (C:=C) (log_read C)).choose_spec _
theorem in_whole (x : Space C) :
    mem x (whole C) ↔ ∃ y, x = .inl y := by
  exact ((classObj (C:=C) (all_read C)).choose_spec x).trans (exists_congr fun _ => (true_and _).to_iff)

variable (G : HeadData P)
theorem cap_ord : Head.Ord (rel G C) (cap C) := by
  constructor
  · intro x l y m
    obtain ⟨z,o,rfl⟩ := (below_cap C _).mp l
    obtain ⟨u,e,rfl⟩ := (pure _ _).mp m
    exact (below_cap C _).mpr ⟨u,⟨o.2 _ e,fun t h => o.2 _ (o.1 _ e _ h)⟩,rfl⟩
  intro x l
  obtain ⟨z,o,rfl⟩ := (below_cap C _).mp l
  exact ((ord_ground G C _).mpr o).1

variable {C G} {i a v t : Space C} {j g b : W}
theorem take (r : Runs P j g b) (l : Levels.Row (rel G C) (.inl g) i a v t) :
    Levels.Row (rel G C) (log C) i a v t := by
  obtain ⟨x,m,p⟩ := l
  obtain ⟨y,e,rfl⟩ := (pure _ _).mp m
  exact ⟨_,(in_log C _).mpr ⟨_,⟨j,g,b,r,e⟩,rfl⟩,p⟩

theorem source (r : Levels.Row (rel G C) (log C) i a v t) :
    ∃ j g b, Runs P j g b ∧ Levels.Row (rel G C) (.inl g) i a v t := by
  obtain ⟨x,m,p⟩ := r
  obtain ⟨y,⟨j,g,b,s,l⟩,rfl⟩ := (in_log C _).mp m
  exact ⟨j,g,b,s,.inl y,l,p⟩

#print axioms cap_ord
#print axioms source
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
