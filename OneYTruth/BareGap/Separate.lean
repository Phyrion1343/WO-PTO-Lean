import OneYTruth.BareGap.Known

/-! Pairing, union and bounded separation in the extension by definable classes. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

variable (G : HeadData P)
def relate (C : Coding H P) (a o : Space C) (i : ℕ) (x y : Space C) : Prop :=
  match i with
  | 0 => mem x y
  | 1 => mem x (.inl G.omega)
  | 3 => x = a
  | 5 => x = o
  | 7 => x = .inl G.omega
  | 9 => mem x a
  | _ => False

variable (a o : Space C)

theorem pair (x y : Space C) : ∃ t, ∀ z, mem z t ↔ z = x ∨ z = y := by
  apply make
  · refine Coding.Unary.old ?_
    intro X Γ f v
    have k : Known Γ (Sum.inl ∘ f : X → Space C) := .inl ⟨_,v,rfl⟩
    exact (Known.eq k (.const _ x)).or (Known.eq k (.const _ y))
  exact ((Set.finite_singleton y).insert x).preimage Sum.inr_injective.injOn

theorem union (x : Space C) : ∃ t, ∀ z, mem z t ↔ ∃ u, mem u x ∧ mem z u := by
  apply make
  · refine Coding.Unary.old ?_
    intro X Γ f v
    have k : Known Γ (Sum.inl ∘ f : X → Space C) := .inl ⟨_,v,rfl⟩
    exact Known.bounded (Known.const Γ x) (Q:=fun i u => mem (.inl (f i)) u)
      fun π m _ l => Known.mem (k.comp (π:=π) m) l
  have e := (finite x).biUnion (t:=fun t => kids (.inr t)) (fun _ _ => finite _)
  refine e.subset ?_
  rintro z ⟨u|u,l,r⟩
  · exact False.elim r
  exact Set.mem_iUnion₂.mpr ⟨u,l,r⟩

theorem matrix {p : Formula} (m : Matrix true p)
    {σ : X → ℕ → Space C} (ζ : ℕ → Space C → Prop)
    (d : ∀ i, Known Γ (fun x => σ x i)) :
    Def V Γ (fun x => p.Real (relate G C a o) (fun _ => True) (σ x) ζ) := by
  induction m generalizing X with
  | eq i j => exact Known.eq (d i) (d j)
  | mem i j => exact Known.mem (d i) (d j)
  | neg _ ih => exact (ih d).neg
  | both _ _ ih jh => exact (ih d).and (jh d)
  | exists' i q => cases q
  | @bd p i j ne _ ih =>
    simp only [bounded,Real,bel,update_self,update_of_ne ne.symm]
    refine Known.bounded (d j)
      (Q:=fun x z => p.Real (relate G C a o)
        (fun _ => True) (update (σ x) i z) ζ) ?_
    intro Y Δ π b z v
    refine ih (σ:=fun y => update (σ (π y)) i (z y)) ?_
    intro l
    by_cases e : l = i
    · simp only [e,update_self]
      exact v
    simp only [update_of_ne e]
    exact (d l).comp (π:=π) b

theorem separate {p : Formula} (m : Matrix true p)
    (σ : ℕ → Space C) (ζ : ℕ → Space C → Prop) :
    ∃ y, ∀ x, mem x y ↔ mem x (σ 1) ∧ p.Real (relate G C a o) (fun _ => True) (update σ 0 x) ζ := by
  apply make
  · refine Coding.Unary.old ?_
    intro X Γ f d
    refine (apply_unary (C:=C) (Q:=base (σ 1)) (members (σ 1)) d).and
      (matrix G a o m (σ:=fun x => update σ 0 (.inl (f x))) ζ ?_)
    intro i
    by_cases e : i = 0
    · simp only [e,update_self]
      exact .inl ⟨_,d,rfl⟩
    simp only [update_of_ne e]
    exact Known.const _ _
  exact (finite _).subset fun _ k => k.1

#print axioms separate
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
