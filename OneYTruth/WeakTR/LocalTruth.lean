import OneYTruth.WeakTR.SchemeEval

/-! Changing assignments and reading low formulas back in a three-sorted frame. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem vars (h : Low φ) {u v : Assign A}
    (a : ∀ i, φ.free .num i → σ i = u i) (b : ∀ j, φ.free .set j → τ j = v j) :
    eval M E σ τ φ ↔ eval M E u v φ := by
  induction h generalizing σ τ u v with
  | bot => rfl
  | equ i j | tst _ i j =>
    simp only [equ,tst,eval,a i ⟨rfl,.inl rfl⟩,a j ⟨rfl,.inr rfl⟩]
  | bit i j => simp only [bit,eval,a i (.inl ⟨rfl,rfl⟩),b j (.inr ⟨rfl,rfl⟩)]
  | occ k i j =>
    simp only [occ,eval,a i (.inr (.inl ⟨rfl,0,rfl⟩)),b j (.inr (.inr (.inl ⟨rfl,0,rfl⟩)))]
  | imp _ _ f g =>
    exact imp_congr (f (fun _ l => a _ (.inl l)) (fun _ l => b _ (.inl l)))
      (g (fun _ l => a _ (.inr l)) (fun _ l => b _ (.inr l)))
  | num i _ f =>
    simp only [eval]
    refine forall_congr' fun z => imp_congr_right fun _ => f ?_ (fun j l => b j ⟨by simp,l⟩)
    intro j l
    by_cases t : j = i
    · simp [t]
    rw [update_of_ne t,update_of_ne t,a _ ⟨fun _ => t,l⟩]
  | real i _ f =>
    simp only [eval]
    refine forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ =>
      f (fun j l => a j ⟨by simp,l⟩) ?_
    intro j l
    by_cases t : j = i
    · simp [t]
    rw [update_of_ne t,update_of_ne t,b _ ⟨fun _ => t,l⟩]

def Agrees (M : Obj A → Prop) (J K : Obj A → Obj A → Prop) :=
  ∀ i x, mem i (omega A) → M x → IsReal x → (J i x ↔ K i x)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem calls (h : Low φ) (d : ∀ k, φ.free .ord k → Agrees M (E k) (F k))
    (a : ∀ i, mem (σ i) (omega A)) (b : ∀ j, M (τ j) ∧ IsReal (τ j)) :
    eval M E σ τ φ ↔ eval M F σ τ φ := by
  induction h generalizing σ τ with
  | bot | equ | tst | bit => rfl
  | occ k i j => exact d k (.inl ⟨rfl,0,rfl⟩) _ _ (a i) (b j).1 (b j).2
  | imp _ _ f g =>
    exact imp_congr (f (fun _ l => d _ (.inl l)) a b) (g (fun _ l => d _ (.inr l)) a b)
  | num i _ f =>
    simp only [eval]
    refine forall_congr' fun z => imp_congr_right fun r => f (fun _ l => d _ ⟨by simp,l⟩) ?_ b
    intro j
    by_cases t : j = i
    · rwa [t,update_self]
    rw [update_of_ne t]; exact a _
  | real i _ f =>
    simp only [eval]
    refine forall_congr' fun z => imp_congr_right fun r => imp_congr_right fun p =>
      f (fun _ l => d _ ⟨by simp,l⟩) a ?_
    intro j
    by_cases t : j = i
    · rw [t,update_self]; exact ⟨r,p⟩
    rw [update_of_ne t]; exact b _

noncomputable abbrev unbox (A : Numbers B) (r : Real A) := obj A r.val

def interpret {C : Type} (e : C → Obj A → Obj A → Prop) (Z : C) : Class A :=
  fun i r => e Z (num A i) (unbox A r)

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem decoded {C : Type} (e : C → Obj A → Obj A → Prop) (h : Low φ)
    (v : Val N (Real A) C) :
    eval L (e ∘ v.ord) (num A ∘ v.num) (unbox A ∘ v.real) φ ↔
      (frame A (interpret e)).holds v φ := by
  induction h generalizing v with
  | bot | bit | occ =>
    first | rfl | exact bits _ _ _
  | equ i j => exact (SetTree.injective A).eq_iff.trans (s.eq _ _).symm
  | tst t i j => exact test_num A t _ _
  | imp _ _ f g => exact imp_congr (f v) (g v)
  | num i _ f =>
    simp only [eval,Frame.holds]
    constructor
    · intro l n
      apply (f _).mp
      rw [comp_update]
      exact l _ (full _ _)
    intro l z u
    obtain ⟨n,rfl⟩ := (numbers _ _).mp u
    rw [← comp_update]
    exact (f {v with num := update v.num i n}).mpr (l n)
  | real i _ f =>
    simp only [eval,Frame.holds]
    constructor
    · intro l r
      apply (f _).mp
      rw [comp_update]
      exact l _ r.property (subset _ _)
    intro l z u w
    obtain ⟨r,rfl⟩ := w.name u
    change eval L _ _ (update (unbox A ∘ v.real) i (unbox A r)) _
    rw [← comp_update]
    exact (f {v with real := update v.real i r}).mpr (l r)

#print axioms decoded
end Inner

end OneY.WeakTR.Source
