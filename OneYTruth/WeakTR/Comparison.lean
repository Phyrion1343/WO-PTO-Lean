import OneYTruth.WeakTR.Selection

/-! The choice graph stays within the allowed quantifier fragment. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty O]
namespace Defined

theorem mem {i : X → N} {U : X → R}
    (a : Term Γ.num i) (b : Term Γ.real U) :
    Defined B Γ (fun x => B.mem (i x) (U x)) :=
  ⟨bit 0 0,fun _ => i,fun _ => U,fun _ _ => Classical.arbitrary O,.bit _ _,
    fun _ => a,fun _ => b,fun _ => Term.const _,fun _ => Iff.rfl⟩

variable [Nonempty R]

theorem test (t : ℕ) {i j : X → N}
    (a : Term Γ.num i) (b : Term Γ.num j) :
    Defined B Γ (fun x => B.test t (i x) (j x)) :=
  ⟨tst t 0 1,interlace (fun _ => i) (fun _ => j),fun _ _ => Classical.arbitrary R,
    fun _ _ => Classical.arbitrary O,.tst _ _ _,Term.interlace (fun _ => a) (fun _ => b),
    fun _ => Term.const _,fun _ => Term.const _,fun _ => Iff.rfl⟩

theorem eqN {c : Bool} (s : Model c B) {i j : X → N}
    (a : Term Γ.num i) (b : Term Γ.num j) :
    Defined B Γ (fun x => i x = j x) :=
  ⟨equ 0 1,interlace (fun _ => i) (fun _ => j),fun _ _ => Classical.arbitrary R,
    fun _ _ => Classical.arbitrary O,.equ _ _,Term.interlace (fun _ => a) (fun _ => b),
    fun _ => Term.const _,fun _ => Term.const _,fun _ => s.eq _ _⟩

variable [Nonempty N]

theorem joined {U V W : X → R} (u : Term Γ.real U) (v : Term Γ.real V)
    (w : Term Γ.real W) : Defined B Γ (fun x => Joined B (U x) (V x) (W x)) := by
  unfold Joined
  apply allN
  intro Y Δ π f k l
  refine (mem l (f.real w)).iff ?_
  apply exN
  intro Z Θ ρ g i a
  refine (test _ (g.num l) a).and (((test _ (g.num l) a).and (mem a (g.real (f.real u)))).or ?_)
  apply exN
  intro T Λ σ h j b
  exact (test _ (h.num a) b).and ((test _ (h.num (g.num l)) b).and
    (mem (h.num a) (h.real (g.real (f.real v)))))

theorem pre (G : O) (c : N) {U V : X → R} (u : Term Γ.real U) (v : Term Γ.real V) :
    Defined B Γ (fun x => Pre B G c (U x) (V x)) := by
  unfold Pre
  apply exR
  intro Y Δ π f W w
  exact (joined (f.real u) (f.real v) w).and (atClass (Term.const G) (Term.const c) w)

theorem first (G : O) (c : N) {p : X → R → Prop} {U : X → R} (u : Term Γ.real U)
    (d : ∀ {Y} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ V, Term Δ.real V → Defined B Δ (fun y => p (π y) (V y))) :
    Defined B Γ (fun x => First B G c (p x) (U x)) := by
  refine (d id ⟨fun t => t,fun t => t,fun t => t⟩ _ u).and ?_
  apply allR
  intro Y Δ π f V v
  exact (d π f V v).imp (pre G c v (f.real u)).neg

theorem before_def {L : X → R} {i j : X → N}
    (l : Term Γ.real L) (a : Term Γ.num i) (b : Term Γ.num j) :
    Defined B Γ (fun x => before B (L x) (i x) (j x)) := by
  unfold before
  apply exN
  intro Y Δ π f k t
  exact (test _ t (f.num a)).and ((test _ t (f.num b)).and (mem t (f.real l)))

omit [Nonempty R] in
theorem same {U V : X → R} (u : Term Γ.real U) (v : Term Γ.real V) :
    Defined B Γ (fun x => B.read (U x) = B.read (V x)) := by
  simp only [funext_iff,eq_iff_iff]
  apply allN
  intro Y Δ π f i t
  exact (mem t (f.real u)).iff (mem t (f.real v))

end Defined
#print axioms Defined.first

end OneY.WeakTR.Source
