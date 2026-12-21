import OneYTruth.WeakTR.NaturalOrder

/-! Dependent choice by a single weak recursion along the internal natural numbers. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {b : Bool} {p : R → R → Prop}

def Next (B : Structure N R O) (G : O) (c : N) (p : R → R → Prop) (U V : R) :=
  First B G c (p U) V

omit [Nonempty O] in
theorem next_left (s : Model b B) (d : RealRel B p) {G : O} {c : N} {U V : R}
    (e : B.read U = B.read V) (W : R) : Next B G c p U W ↔ Next B G c p V W := by
  have eq : p U = p V := funext fun Z => propext (d.left s e Z)
  unfold Next
  rw [eq]

theorem next_def (G : O) (c : N) (d : RealRel B p) : RealRel B (Next B G c p) := by
  intro X Γ U V u v
  exact Defined.first G c (p:=fun x => p (U x)) v fun _ f _ w => d _ _ (f.real u) w

def NextRule (B : Structure N R O) (A : Numbers B) (q : R → R → Prop)
    (U : R) (i : N) (V : R) (H : O) :=
  (i = A.raw.zero ∧ B.read V = B.read U) ∨
    ∃ j, B.test Raw.succIndex j i ∧ ∃ W, atStage B H j W ∧ q W V

theorem next_rule (s : Model b B) (A : Numbers B) {q : R → R → Prop} (g : RealRel B q)
    (U : R) : StepRule B (NextRule B A q U) := by
  let Γ := three N R O
  have i : Term Γ.num Prod.fst := .inl rfl
  have v : Term Γ.real (fun x => x.2.1) := .inl rfl
  have h : Term Γ.ord (fun x => x.2.2) := .inl rfl
  refine ((Defined.eqN s i (Term.const A.raw.zero)).and (Defined.same v (Term.const U))).or ?_
  apply Defined.exN
  intro Y Δ π f j a
  refine (Defined.test _ a (f.num i)).and ?_
  apply Defined.exR
  intro Z Θ σ t W w
  exact (Defined.atClass (t.ord (f.ord h)) (t.num a) w).and (g _ _ w (t.real (f.real v)))


theorem iterate (s : Model b B) (A : Numbers B) (d : RealRel B p) (U : R) :
    ∃ E, (∀ V, atStage B E A.raw.zero V ↔ B.read V = B.read U) ∧
      ∀ i V, atStage B E (A.raw.S i) V ↔ ∃ W, atStage B E i W ∧ p W V := by
  obtain ⟨E,h⟩ := nat_solve s A (next_rule s A d U)
  refine ⟨E,fun V => ?_,fun i V => ?_⟩
  · obtain ⟨H,_,f⟩ := h A.raw.zero
    rw [f,NextRule]
    exact ⟨fun a => a.elim And.right fun ⟨j,l,_⟩ =>
      (A.succ_ne j ((A.raw.succ_graph _ _).mp l).symm).elim,fun a => .inl ⟨rfl,a⟩⟩
  obtain ⟨H,a,f⟩ := h (A.raw.S i)
  rw [f,NextRule]
  constructor
  · rintro (⟨e,_⟩|⟨j,l,W,m,t⟩)
    · exact (A.succ_ne i e).elim
    obtain rfl := A.succ_inj ((A.raw.succ_graph _ _).mp l)
    exact ⟨_,((a _ _).mp m).2,t⟩
  rintro ⟨W,m,t⟩
  exact .inr ⟨_,(A.raw.succ_graph _ _).mpr rfl,W,(a i W).mpr ⟨A.lt_succ i,m⟩,t⟩

#print axioms iterate

end OneY.WeakTR.Source
