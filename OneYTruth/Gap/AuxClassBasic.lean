import OneYTruth.Gap.AuxClassBound

/-! Pairing, union and separation for pure bounded matrices. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}


namespace Tower
open SetTree (Obj Expr)
variable {A : SetTree.Arithmetic B.test B.sets}
open scoped Classical
noncomputable section
open Thin Reduct Second.Formula

def V (a o : U B A) (i : ℕ) (x y : U B A) : Prop :=
  match i with
  | 0 => mem x y
  | 1 => mem x (.inl (SetTree.omega A))
  | 3 => x = a
  | 5 => x = o
  | 7 => x = .inl (SetTree.omega A)
  | 9 => mem x a
  | _ => False

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)
variable {Γ : Ctx N R O X} (a o : U B A)

include h
theorem pair (x y : U B A) : ∃ t, ∀ z, mem z t ↔ z = x ∨ z = y := by
  apply make
  · intro X Γ f v
    have k : Known Γ (Sum.inl ∘ f : X → U B A) := .inl ⟨_,v,rfl⟩
    exact (Known.eq h k (.const _ x)).or (Known.eq h k (.const _ y))
  exact ((Set.finite_singleton y).insert x).preimage Sum.inr_injective.injOn

theorem union (x : U B A) : ∃ t, ∀ z, mem z t ↔ ∃ u, mem u x ∧ mem z u := by
  apply make
  · intro X Γ f v
    have k : Known Γ (Sum.inl ∘ f : X → U B A) := .inl ⟨_,v,rfl⟩
    exact Known.bounded h (Known.const Γ x) (Q:=fun i u => mem (.inl (f i)) u)
      fun _ m _ l => Known.mem h (k.comp m) l
  have e := (finite x).biUnion (t:=fun t => kids (.inr t)) (fun _ _ => finite _)
  refine e.subset ?_
  rintro z ⟨u|u,l,r⟩
  · exact False.elim r
  exact Set.mem_iUnion₂.mpr ⟨u,l,r⟩

theorem matrix {p : Formula} (m : Matrix true p)
    {σ : X → ℕ → U B A} (ζ : ℕ → U B A → Prop)
    (d : ∀ i, Known Γ (fun x => σ x i)) :
    Def B Γ (fun x => p.Real (V a o) (fun _ => True) (σ x) ζ) := by
  induction m generalizing X with
  | eq i j => exact Known.eq h (d i) (d j)
  | mem i j => exact Known.mem h (d i) (d j)
  | neg _ ih => exact (ih d).neg
  | both _ _ ih jh => exact (ih d).and (jh d)
  | exists' i q => cases q
  | @bd p i j ne _ ih =>
    simp only [bounded,Real,bel,update_self,update_of_ne ne.symm]
    refine Known.bounded h (d j)
      (Q:=fun x z => p.Real (V a o)
        (fun _ => True) (update (σ x) i z) ζ) ?_
    intro Y Δ π b z v
    refine ih (σ:=fun y => update (σ (π y)) i (z y)) ?_
    intro l
    by_cases e : l = i
    · simp only [e,update_self]
      exact v
    simp only [update_of_ne e]
    exact (d l).comp b

theorem separate {p : Formula} (m : Matrix true p)
    (σ : ℕ → U B A) (ζ : ℕ → U B A → Prop) :
    ∃ y, ∀ x, mem x y ↔ mem x (σ 1) ∧ p.Real (V a o) (fun _ => True) (update σ 0 x) ζ := by
  apply make
  · intro X Γ f d
    refine (members h (σ 1) d).and
      (matrix h a o m (σ:=fun x => update σ 0 (.inl (f x))) ζ ?_)
    intro i
    by_cases e : i = 0
    · simp only [e,update_self]
      exact .inl ⟨_,d,rfl⟩
    simp only [update_of_ne e]
    exact Known.const _ _
  exact (finite _).subset fun _ k => k.1

#print axioms separate
end
end Tower
end OmegaY.PTO.Gap.Aux
