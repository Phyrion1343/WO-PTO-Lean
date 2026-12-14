import OneYTruth.Gap.Chart
import OneYTruth.Gap.Closure
import OneYTruth.Gap.Stages

/-!
# Fixed thin sentences and two comparison reductions

An external index i always denotes dimension i+1. The calculus uses the
library's extension by arithmetic tests and full-domain recursive orders.
A presentation theorem for the bare set language with arbitrary declared
domains is a separate obligation. The lower and upper constructions below
are sufficient conditions. Neither construction is postulated as an axiom.
-/
namespace OmegaY.PTO.Gap.Thin
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct
variable {U : Type} {V : ℕ → U → U → Prop} {exhaust : Bool} {i n r : ℕ}

def theory (exhaust : Bool) (i : ℕ) : Set Formula := Sentences Truth.checks (i+1) exhaust
abbrev Model (exhaust : Bool) (i : ℕ) (V : ℕ → U → U → Prop) :=
  Universe Truth.checks (i+1) exhaust V

theorem model_iff [Nonempty U] :
    (∀ p ∈ theory exhaust i, Valid V (fun _ => True) p) ↔
      Nonempty (Model exhaust i V) := presentations

theorem concrete (M : Model exhaust i V) (N : Num V) :
    ∃ d f b c s u t H l, Check.Layout V (i+1) N.val M.height d f M.omega b c s u t ∧
      Levels.History V (Truth.tests V) c H l ∧
      ∃ v T, Levels.Row V H M.height M.carrier v T ∧ Truth.RowTest V M.carrier v T := by
  obtain ⟨d,f,b,c,s,u,t,H,l,g,h,v,T,a⟩ := M.read N
  rw [Truth.local_exact] at h
  exact ⟨d,f,b,c,s,u,t,H,l,g,h,v,T,a,(h.2.2.2.1 _ _ _ _ a).2.2.1⟩

theorem proof_iff {p : Formula} :
    Derives outer (theory exhaust i) (tr p) ↔
      ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop),
        Frame V (fun _ => True) → Model exhaust i V → Valid (Tests V) (Reals V) p := by
  rw [objects (Γ := theory exhaust i) (fun _ h => Sentences.first h)]
  constructor
  · exact fun d _ _ W F M => d W F (model_iff.mpr ⟨M⟩)
  · intro h U _ V F p
    obtain ⟨M⟩ := model_iff.mp p
    exact h V F M

theorem order_iff {P : Presentation} :
    Proven outer (theory exhaust i) P ↔
      ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop),
        Frame V (fun _ => True) → Model exhaust i V →
        IsStrictTotalOrder (Num V) (Tests V (indexOf P.index)) ∧
        Induct (Reals V) (Tests V (indexOf P.index)) := by
  change Derives outer _ (tr (Descent.paperWO P.index)) ↔ _
  rw [proof_iff]
  constructor
  · intro h N _ W F M
    letI := F.sorts.num
    obtain ⟨x⟩ := F.sorts.num
    obtain ⟨A,ha⟩ := F.aca.existsSet
    exact (Descent.paperWO_real F.aca _).mp (h W F M (fun _ => x) (fun _ => A) (fun _ => ha))
  · intro h N _ W F M _ _ _
    letI := F.sorts.num
    exact (Descent.paperWO_real F.aca _).mpr (h W F M)

section Pull
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

/-- Atomic compatibility moves the first-order number laws from the
source model. The target's collection of reals plays no role here. -/
theorem move (e : N ≃ Num V) (test : ∀ j x y, Tests V j (e x) (e y) ↔ W j x y)
    (p : Formula) (fo : p.firstOrder) (σ : ℕ → N) (η : ℕ → N → Prop) (ζ : ℕ → Num V → Prop) :
    p.Real W D σ η ↔ p.Real (Tests V) (Reals V) (e ∘ σ) ζ := by
  induction p generalizing σ with
  | eq => simp [Formula.Real]
  | rel => exact (test _ _ _).symm
  | mem | exSet => exact fo.elim
  | neg _ ih => exact not_congr (ih fo _)
  | and _ _ ih jh => exact and_congr (ih fo.1 _) (jh fo.2 _)
  | ex x p ih =>
    rw [Formula.Real,Formula.Real,← e.exists_congr_right]
    exact exists_congr fun u => by rw [← Function.comp_update]; exact ih fo _

theorem frame_of_tower (g : Delta.Graphs V) (T : Readback.Tower W D V)
    (lt : ∀ x y, Mem V (T.e x).val (T.e y).val ↔ W lessIndex x y) :
    Frame V (fun _ => True) := by
  apply g.frame
  · intro x y
    obtain ⟨a,rfl⟩ := T.e.surjective x
    obtain ⟨b,rfl⟩ := T.e.surjective y
    exact (lt a b).trans (T.tests _ _ _).symm
  · intro p hp σ ζ _
    obtain ⟨A,ha⟩ := T.head.existsSet
    have x := T.head.base _ (.number hp) (T.e.symm ∘ σ) (fun _ => A) (fun _ => ha)
    have y := (move T.e T.tests p (pa_correct _ hp).1 _ _ ζ).mp x
    simpa [Function.comp_def] using y

end Pull


/-- This obligation refers to concrete arithmetic evaluations. It
does not quantify over proofs or assume the WO result in the target. -/
structure Construction (exhaust : Bool) (i : ℕ) {N : Type}
    (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) where
  U : Type
  V : ℕ → U → U → Prop
  model : Model exhaust i V
  tower : Readback.Tower W D V
  agree : ∀ x y, Mem V (tower.e x).val (tower.e y).val ↔ W lessIndex x y
  graphs : ∀ j : ℕ, ∃ f, ∀ x y, V (2*j+2) x y ↔ Graph.Entry V f x y

theorem Construction.frame {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    (A : Construction exhaust i W D) : Frame A.V (fun _ => True) := by
  choose g h using A.graphs
  exact frame_of_tower ⟨A.model.toHeadData,g,h⟩ A.tower A.agree

theorem Construction.back {N : Type} [Nonempty N] {W : ℕ → N → N → Prop}
    {D : (N → Prop) → Prop} (A : Construction exhaust i W D) {P : Presentation}
    (d : Proven outer (theory exhaust i) P) : Induct D (W (indexOf P.index)) := by
  letI : Nonempty A.U := ⟨A.model.omega⟩
  exact A.tower.back P.index ((proof_iff (p := Descent.paperWO P.index)).mp d A.V A.frame A.model)

def Interpreted (exhaust : Bool) (i d : ℕ) : Prop :=
  ∀ {N : Type} [Nonempty N] [Countable N] (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop),
    Countable {A // D A} → ModelOf paBase W D → (∀ p ∈ theoryAt (d+1), Valid W D p) →
    Nonempty (Construction exhaust i W D)

theorem upper {d : ℕ} (m : Interpreted exhaust i d) :
    woPTO outer (theory exhaust i) ≤ b (d+2) ∧ woPTO outer (theory exhaust i) < omegaType := by
  apply Readback.fixed_dimension (d := d)
  intro F _ sub N _ _ W D count base hyp
  obtain ⟨A⟩ := m W D count base hyp
  letI : Nonempty A.U := ⟨A.model.omega⟩
  refine ⟨A.U,A.V,fun _ => True,A.frame.non,fun p hp => ?_,⟨A.tower⟩⟩
  exact (sub hp).elim (A.frame.core p) (model_iff.mpr ⟨A.model⟩ p)

/-- A single model may use its own ordinal coordinate type. All input
codes still have to be elements of that same model. -/
structure LocalData (M : Model exhaust i V) (k r : ℕ) where
  X : Type
  [ord : LinearOrder X]
  [num : LinearOrder (Num V)]
  a : X
  γ : X
  below : γ < a
  C : Chart M.toHeadData a
  S : InternalHull.Syntax (Num V) X k (r+1)
  R : InternalHull.Rel k (r+1) X
  search : Chart.Searches C S R
  displays : Chart.Displays C S R γ

def Realized (exhaust : Bool) (i k r : ℕ) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop), Frame V (fun _ => True) →
    ∀ M : Model exhaust i V, Nonempty (LocalData M k r)

theorem lower {k : ℕ} (build : Realized exhaust i k r) :
    Derives outer (theory exhaust i) (tr (Sentence.scheme k r)) := by
  apply proof_iff.mpr
  intro N _ W F M
  obtain ⟨A⟩ := build W F M
  letI := A.ord
  letI := A.num
  exact (A.C.codes M.no A.search A.below A.displays).valid

theorem comparison
    (build : ∀ n r, ∃ i, Realized exhaust i (n+1) r)
    (compile : ∀ i P, Proven outer (theory exhaust i) P → ∃ d, Heap.State.Translates d P.lt) :
    (⨆ i, woPTO outer (theory exhaust i)) = omegaType := by
  apply Reduct.comparison _ _ compile
  intro n r
  obtain ⟨i,h⟩ := build n r
  exact ⟨i,lower h⟩

theorem bounds
    (build : ∀ n r, Realized exhaust n (n+1) r)
    (compile : ∀ n, Stages.Upper outer (theory exhaust n) (n+2)) :
    (∀ n, b (n+2) ≤ woPTO outer (theory exhaust n) ∧
      woPTO outer (theory exhaust n) ≤ b (n+3) ∧ woPTO outer (theory exhaust n) < omegaType) ∧
      (⨆ i, woPTO outer (theory exhaust i)) = omegaType := by
  constructor
  · intro n
    have bd := (compile n).bound
    have ub := csSup_le' bd
    refine ⟨?_,ub,ub.trans_lt (rho_lt (root _))⟩
    apply (fixed_fair_lub (n+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,h,l⟩ := Reduct.lower (lower (build n r))
    exact l.trans (le_csSup ⟨_,bd⟩ ⟨P,h,rfl⟩)
  · exact comparison (fun n r => ⟨n,build n r⟩) (fun i P h => ⟨_,compile i P h⟩)

#print axioms model_iff
#print axioms concrete
#print axioms proof_iff
#print axioms order_iff
#print axioms frame_of_tower
#print axioms Construction.back
#print axioms upper
#print axioms lower
#print axioms comparison
#print axioms bounds

end OmegaY.PTO.Gap.Thin
