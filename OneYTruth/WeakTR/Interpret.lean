import OneYTruth.WeakTR.Inventory

/-! The semantic obligation at a fresh name involves only the smaller names. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ} {Γ : Sheet}

variable {B : Diagram} {v w : Names} {r : Request} {n : ℕ}

def result (B : Diagram) (v : Names) (p : Form) (E : ℕ) :=
  InternalWO B (v.real 1) (v.real 2) → ∀ i, ∃ H,
    Earlier B (v.real 1) (v.real 2) E i H ∧
    ∀ X, atStage B E i X ↔ B.mem i (v.real 1) ∧
      B.holds ⟨update v.num 0 i, update v.real 0 X, update (update v.ord 1 E) 0 H⟩ p

def check (B : Diagram) (v : Names) (y : ℕ) : Request → Prop
  | .pick σ s x p =>
    let u := v.subst (Env.read σ)
    B.holds (u.write s x y) p → B.holds u (.all s x p)
  | .seal σ p => result B (v.subst (Env.read σ)) p y
  | .sectionAt σ p i =>
    let u := v.subst (Env.read σ)
    B.holds ⟨update u.num 0 (v.num i),u.real,update (update u.ord 1 (v.ord (key σ p))) 0 y⟩ (row p)

def Request.sort : Request → Kind
  | .pick _ s _ _ => s
  | .seal .. | .sectionAt .. => .ord

def Installed (B : Diagram) (v : Names) (n : ℕ) :=
  ∀ r : Request, r.legal → name r < n → check B v (v.value r.sort (name r)) r

def Agrees (v w : Names) (n : ℕ) := ∀ s i, i < n → v.value s i = w.value s i

theorem Agrees.fixed (a : Agrees v w n) (l : Older σ n) :
    v.subst (Env.read σ) = w.subst (Env.read σ) := by
  have f : v.num ∘ (Env.read σ).num = w.num ∘ (Env.read σ).num :=
    funext fun i => a .num _ (l _ i)
  have g : v.real ∘ (Env.read σ).real = w.real ∘ (Env.read σ).real :=
    funext fun i => a .set _ (l _ i)
  have t : v.ord ∘ (Env.read σ).ord = w.ord ∘ (Env.read σ).ord :=
    funext fun i => a .ord _ (l _ i)
  simp only [Val.subst,f,g,t]

theorem Agrees.check (a : Agrees v w n) (l : name r ≤ n) (d : check B v y r) :
    Book.check B w y r := by
  cases r with
  | pick σ s x p =>
    rw [Book.check,a.fixed ((pick_old σ s x p).mono l)] at d
    exact d
  | «seal» σ p =>
    rw [Book.check,a.fixed ((key_old σ p).mono l)] at d
    exact d
  | sectionAt σ p i =>
    obtain ⟨k,t⟩ := prior σ p i
    have e : v.num i = w.num i := a .num _ (t.trans_le l)
    have f : v.ord (key σ p) = w.ord (key σ p) := a .ord _ (k.trans_le l)
    simp only [Book.check,a.fixed ((key_old σ p).mono (k.le.trans l)),e,f] at d
    exact d

theorem deliver (m : Models B Flat.axioms) (old : Installed B v (name r))
    (d : r.legal) : ∃ y, check B v y r := by
  cases r with
  | pick σ s x p =>
    let u := v.subst (Env.read σ)
    by_cases a : B.holds u (.all s x p)
    · exact ⟨0,fun _ => a⟩
    obtain ⟨i,z⟩ := not_forall.mp (mt (Frame.all_names B u s x p).mpr a)
    exact ⟨i,fun h => (z h).elim⟩
  | «seal» σ p =>
    have a := (read_recursion B (v.subst (Env.read σ)) p).mp
      (m _ (Flat.Law.recurs d.1 d.2) _)
    by_cases b : InternalWO B ((v.subst (Env.read σ)).real 1) ((v.subst (Env.read σ)).real 2)
    · obtain ⟨e,t⟩ := a b
      exact ⟨e,fun _ => t⟩
    exact ⟨0,fun h => (b h).elim⟩
  | sectionAt σ p i =>
    let u := v.subst (Env.read σ)
    have f : result B u p (v.ord (key σ p)) :=
      old (.seal σ p) d (prior σ p i).1
    by_cases b : InternalWO B (u.real 1) (u.real 2)
    · obtain ⟨H,e,j⟩ := f b (v.num i)
      refine ⟨H,(eval_row _ _ _).mpr fun _ => ?_⟩
      simpa only [update_of_ne (by decide : (1 : ℕ) ≠ 0),update_self] using And.intro e j
    exact ⟨0,(eval_row _ _ _).mpr fun h => (b h).elim⟩

#print axioms deliver

end Book

end OneY.WeakTR.Source
