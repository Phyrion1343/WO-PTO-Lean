import OneYTruth.Gap.Rows

/-!
# Bounded evaluation of a pure head formula in the outer universe

Relativize each quantifier to the actual named carrier. Slots 0 and 8
are the two inputs, 13 is the carrier. Slots 1 through 7 and 9 through
12 remain available for extra bounded tests. This translation does
not imply unrestricted absoluteness of truth for varying carriers.
-/
namespace OmegaY.PTO.Gap.Thin.HeadTest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {σ : ℕ → Old V} {τ : ℕ → U} {p : Formula}

def slot (i : ℕ) := if i = 0 then 0 else if i = 1 then 8 else i+16

theorem inj : Injective slot := by
  intro i j e
  unfold slot at e
  split_ifs at e <;> omega

def form : Formula → Formula
  | .eq i j => .eq (slot i) (slot j)
  | .rel _ i j => bel (slot i) (slot j)
  | .and p q => .and (form p) (form q)
  | .neg p => .neg (form p)
  | .ex i p => bounded (slot i) 13 (form p)
  | _ => .eq 0 0

theorem small (p : Formula) : Matrix true (form p) := by
  induction p with
  | eq | mem | exSet => exact .eq _ _
  | rel => exact .mem _ _
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .both ih jh
  | ex _ _ ih => exact .bd _ _ (by unfold slot; split_ifs <;> omega) ih

theorem fresh (p : Formula) : ¬(form p).free false 2 := by
  have a (i) : 2 ≠ slot i := by unfold slot; split_ifs <;> omega
  induction p <;> simp_all [form,free,bounded,bel]

structure Fits (H : HeadData V) (σ : ℕ → Old V) (τ : ℕ → U) : Prop where
  head : τ 13 = H.carrier
  vars : ∀ i, τ (slot i) = (σ i).val

theorem Fits.step (b : Fits H σ τ) (i : ℕ) (x : Old V) :
    Fits H (update σ i x) (update τ (slot i) x.val) := by
  constructor
  · rw [update_of_ne (show 13 ≠ slot i by unfold slot; split_ifs <;> omega),b.head]
  intro j
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne (fun h => e (inj h)),update_of_ne e,b.vars]

theorem exists_real {q : Formula} {i : ℕ}
    (b : Fits H σ τ)
    (ih : ∀ {σ τ}, Fits H σ τ → (EdgeCode.Sat V (form q) τ ↔
      q.Real (part V) (fun _ => True) σ (fun _ _ => False))) :
    EdgeCode.Sat V (form (.ex i q)) τ ↔
      (.ex i q : Formula).Real (part V) (fun _ => True) σ (fun _ _ => False) := by
  have ne : 13 ≠ slot i := by unfold slot; split_ifs <;> omega
  change (∃ u, Mem V (update τ (slot i) u (slot i)) (update τ (slot i) u 13) ∧
    EdgeCode.Sat V (form q) (update τ (slot i) u)) ↔ ∃ x : Old V, _
  simp only [update_self,update_of_ne ne,b.head,← H.old]
  exact ⟨fun ⟨x,m,h⟩ => ⟨⟨x,m⟩,(ih (b.step i ⟨x,m⟩)).mp h⟩,
    fun ⟨x,h⟩ => ⟨x.val,x.property,(ih (b.step i x)).mpr h⟩⟩

theorem correct (m : Matrix false p) (b : Fits H σ τ) :
    EdgeCode.Sat V (form p) τ ↔ p.Real (part V) (fun _ => True) σ (fun _ _ => False) := by
  induction m generalizing σ τ with
  | eq x y =>
    simp only [EdgeCode.Sat,form,Real,b.vars,Subtype.val_inj]
  | mem x y =>
    simp only [EdgeCode.Sat,bel,form,Real,b.vars,part]
  | neg _ ih => exact not_congr (ih b)
  | both _ _ ih jh => exact and_congr (ih b) (jh b)
  | exists' i _ _ ih => exact exists_real b ih
  | bd i j _ _ ih =>
    apply exists_real (q := (bel i j).and _) b
    intro σ τ h
    refine and_congr (show EdgeCode.Sat V (form (bel i j)) τ ↔ (bel i j).Real (part V) (fun _ => True) σ (fun _ _ => False) from ?_) (ih h)
    simp only [EdgeCode.Sat,bel,form,Real,h.vars,part]

#print axioms correct
end OmegaY.PTO.Gap.Thin.HeadTest
