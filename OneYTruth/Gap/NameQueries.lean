import OneYTruth.Gap.HistoryLeast

/-!
# Interpreting pure formulas on a represented quotient

Codes of names range over the given head. A code need not be unique.
We use the graph test against any representative, so there is no
definable choice function for representatives in the assumptions.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
attribute [local instance] indexOrder
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
  {u v : X → W} {a b : X → Old V}

structure Coding (H : HeadData V) (T : ℕ → W → W → Prop) where
  read : Old V → W
  full : Surjective read
  eq : ∀ {X : Type} {Γ : Set (X → U)} (a b : X → Old V), Term Γ (fun x => (a x).val) →
    Term Γ (fun x => (b x).val) → Def V Γ (fun x => read (a x) = read (b x))
  mem : ∀ {X : Type} {Γ : Set (X → U)} (a b : X → Old V), Term Γ (fun x => (a x).val) →
    Term Γ (fun x => (b x).val) → Def V Γ (fun x => Mem T (read (a x)) (read (b x)))

namespace Coding
variable (C : Coding H T)

def Computed (Γ : Set (X → U)) (u : X → W) :=
  Def V (up Γ (fun j : Old V => j.val)) (fun z => u z.1 = C.read z.2)

variable {C}
namespace Computed

theorem raw (C : Coding H T) (h : Term Γ (fun x => (a x).val)) :
    C.Computed Γ (fun x => C.read (a x)) :=
  C.eq (fun z : X × Old V => a z.1) Prod.snd (h.fst _) (Term.snd _ _)

theorem const (C : Coding H T) (z : W) : C.Computed Γ (fun _ => z) := by
  obtain ⟨x,rfl⟩ := C.full z
  exact raw (a := fun _ => x) C (Term.const _)

theorem comp (h : C.Computed Γ u) (π : Y → X) (m : ∀ t ∈ Γ, Term Δ (t ∘ π)) :
    C.Computed Δ (u ∘ π) := by
  refine Def.comp h (fun z : Y × Old V => (π z.1,z.2)) ?_
  rintro _ (rfl|⟨t,rfl⟩)
  · exact Term.snd _ _
  exact (m _ t.property).fst _

theorem fst (h : C.Computed Γ u) (f : Y → U) :
    C.Computed (up Γ f) (fun z => u z.1) :=
  h.comp Prod.fst (fun t ht => (show Term Γ t from .inl ht).fst _)

theorem bind (h : C.Computed Γ u) {P : X → W → Prop}
    (q : Def V (up Γ (fun j : Old V => j.val)) (fun z => P z.1 (C.read z.2))) :
    Def V Γ (fun x => P x (u x)) := by
  refine ((Def.and h q).ex (olds H)).congr ?_
  intro x
  constructor
  · rintro ⟨_,e,t⟩
    exact e.symm ▸ t
  intro t
  obtain ⟨a,e⟩ := C.full (u x)
  exact ⟨a,e.symm,e.symm ▸ t⟩

theorem eq (h : C.Computed Γ u) (g : C.Computed Γ v) :
    Def V Γ (fun x => u x = v x) :=
  g.bind (P := fun x y => u x = y) h

theorem mem (h : C.Computed Γ u) (g : C.Computed Γ v) :
    Def V Γ (fun x => Mem T (u x) (v x)) :=
  h.bind (P := fun x y => Mem T y (v x))
    ((g.fst (fun j : Old V => j.val)).bind (P := fun x y => Mem T (C.read x.2) y)
      (C.mem (fun z : (X × Old V) × Old V => z.1.2) Prod.snd ((Term.snd _ _).fst _) (Term.snd _ _)))

theorem all {P : X → W → Prop}
    (q : Def V (up Γ (fun j : Old V => j.val)) (fun z => P z.1 (C.read z.2))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  refine (q.all (olds H)).congr ?_
  intro x
  refine ⟨?_,fun t a => t _⟩
  intro t y
  obtain ⟨a,rfl⟩ := C.full y
  exact t a

theorem ex {P : X → W → Prop}
    (q : Def V (up Γ (fun j : Old V => j.val)) (fun z => P z.1 (C.read z.2))) :
    Def V Γ (fun x => ∃ y, P x y) := by
  refine (q.ex (olds H)).congr ?_
  intro x
  refine ⟨fun ⟨a,t⟩ => ⟨_,t⟩,?_⟩
  rintro ⟨y,t⟩
  obtain ⟨a,rfl⟩ := C.full y
  exact ⟨a,t⟩

theorem new (C : Coding H T) (Γ : Set (X → U)) :
    C.Computed (up Γ (fun j : Old V => j.val)) (fun z => C.read z.2) :=
  raw (a := Prod.snd) C (Term.snd Γ _)

theorem extend {σ : X → ℕ → W} (h : ∀ i, C.Computed Γ (fun x => σ x i)) (j i : ℕ) :
    C.Computed (up Γ (fun v : Old V => v.val))
      (fun z => update (σ z.1) j (C.read z.2) i) := by
  by_cases e : i = j
  · subst i; simp only [update_self]; exact new C _
  simp only [update_of_ne e]
  exact (h i).fst _

theorem pure {p : Formula} (m : Matrix false p)
    (σ : X → ℕ → W) (h : ∀ i, C.Computed Γ (fun x => σ x i)) :
    Def V Γ (fun x => EdgeCode.Sat T p (σ x)) := by
  induction m generalizing X with
  | eq i j => exact (h i).eq (h j)
  | mem i j => exact (h i).mem (h j)
  | neg _ ih => exact (ih σ h).neg
  | both _ _ ih jh => exact (ih σ h).and (jh σ h)
  | @exists' p i _ _ ih =>
    exact ex (C := C) (P := fun x y => EdgeCode.Sat T p (update (σ x) i y))
      (ih _ (extend h i))
  | @bd p i j ne _ ih =>
    exact ex (C := C) (P := fun x y => EdgeCode.Sat T ((bel i j).and p) (update (σ x) i y))
      (((extend h i i).mem (extend h i j)).and (ih _ (extend h i)))

theorem of_members (G : HeadData T)
    (h : Def V (up Γ (fun v : Old V => v.val)) (fun z => Mem T (C.read z.2) (u z.1))) :
    C.Computed Γ u := by
  let old := fun v : Old V => v.val
  let π := fun z : (X × Old V) × Old V => (z.1.1,z.2)
  have m : Def V (up (up Γ old) old) (fun z => Mem T (C.read z.2) (u z.1.1)) := by
    refine h.comp π ?_
    rintro _ (rfl|⟨t,rfl⟩)
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  have e := m.iff ((new C _).mem ((new C Γ).fst old))
  exact (all (C := C) (P := fun z y => Mem T y (u z.1) ↔ Mem T y (C.read z.2)) e).congr
    fun _ => ⟨Canonical.ext G _ _,fun r _ => by rw [r]⟩

end Computed
end Coding
#print axioms Coding.Computed.pure
#print axioms Coding.Computed.of_members
end OmegaY.PTO.Gap.Thin.HeadClock
