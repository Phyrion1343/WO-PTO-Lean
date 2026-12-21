import OneYTruth.WeakTR.FlatModel

/-! Every flat step is an instance of the original low formula scheme. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

structure Identifies (B : Structure N R O) (U : Ctx N R (Cl N R) X)
    (Γ : Ctx N R O X) : Prop where
  n : U.num = Γ.num
  r : U.real = Γ.real
  c : ∀ h, h ∈ U.ord → ∃ z, Term Γ.ord z ∧ ∀ x, atStage B (z x) = h x

theorem Identifies.num (h : Identifies B U Γ) : Identifies B U.n Γ.n := by
  refine ⟨by simp [Ctx.n,h.n],by simp [Ctx.n,h.r],?_⟩
  rintro _ ⟨⟨H,m⟩,rfl⟩
  obtain ⟨z,d,e⟩ := h.c H m
  exact ⟨_,d.lift,fun x => e x.1⟩

theorem Identifies.real (h : Identifies B U Γ) : Identifies B U.s Γ.s := by
  refine ⟨by simp [Ctx.s,h.n],by simp [Ctx.s,h.r],?_⟩
  rintro _ ⟨⟨H,m⟩,rfl⟩
  obtain ⟨z,d,e⟩ := h.c H m
  exact ⟨_,d.lift,fun x => e x.1⟩

variable [Nonempty N] [Nonempty R] [Nonempty O] {b : Bool}
theorem Expr.reify (d : Expr B U P) (s : Model b B) (m : Identifies B U Γ) :
    Defined B Γ P := by
  induction d with
  | bot =>
    exact ⟨.bot,fun _ _ => Classical.arbitrary N,fun _ _ => Classical.arbitrary R,
      fun _ _ => Classical.arbitrary O,.bot,fun _ => Term.const _,fun _ => Term.const _,
      fun _ => Term.const _,fun _ => Iff.rfl⟩
  | eq i j => exact Defined.eqN s (m.n ▸ i) (m.n ▸ j)
  | test t i j => exact Defined.test t (m.n ▸ i) (m.n ▸ j)
  | bit i j => exact Defined.mem (m.n ▸ i) (m.r ▸ j)
  | call h i j =>
    obtain ⟨z,l,e⟩ := m.c _ h
    exact (Defined.atClass (B:=B) l (m.n ▸ i) (m.r ▸ j)).congr fun x => by rw [e]
  | arrow _ _ g k => exact (g m).imp (k m)
  | @num X U p _ ih =>
    have d := ih m.num
    apply Defined.allN
    intro Y Δ π f i u
    refine d.comp (π:=fun x => (π x,i x)) ?_
    constructor
    · rintro _ ((rfl|⟨⟨_,a⟩,rfl⟩)|⟨_,h⟩)
      · exact u
      · exact f.num (.inl a)
      exact .inr ⟨_,fun x => h _⟩
    · rintro _ (⟨⟨_,a⟩,rfl⟩|⟨_,h⟩)
      · exact f.real (.inl a)
      exact .inr ⟨_,fun x => h _⟩
    rintro _ (⟨⟨_,a⟩,rfl⟩|⟨_,h⟩)
    · exact f.ord (.inl a)
    exact .inr ⟨_,fun x => h _⟩
  | @real X U p _ ih =>
    have d := ih m.real
    apply Defined.allR
    intro Y Δ π f i u
    refine d.comp (π:=fun x => (π x,i x)) ?_
    constructor
    · rintro _ (⟨⟨_,a⟩,rfl⟩|⟨_,h⟩)
      · exact f.num (.inl a)
      exact .inr ⟨_,fun x => h _⟩
    · rintro _ ((rfl|⟨⟨_,a⟩,rfl⟩)|⟨_,h⟩)
      · exact u
      · exact f.real (.inl a)
      exact .inr ⟨_,fun x => h _⟩
    rintro _ (⟨⟨_,a⟩,rfl⟩|⟨_,h⟩)
    · exact f.ord (.inl a)
    exact .inr ⟨_,fun x => h _⟩

theorem reify (s : Model b B) (a : Op B p) :
    StepRule B (fun i r z => p (atStage B z) i r) := by
  let v : N × R × O → Cl N R := fun x => atStage B x.2.2
  let U : Ctx N R (Cl N R) (N × R × O) := ⟨{Prod.fst},{fun x => x.2.1},{v}⟩
  have t : Visible B U v := Visible.var rfl
  have h : Expr B U (fun x => p (v x) x.1 x.2.1) :=
    a t _ (Sub.self U) Prod.fst (fun x => x.2.1) (.inl rfl) (.inl rfl)
  apply h.reify s
  refine ⟨rfl,rfl,?_⟩
  intro g w
  obtain rfl := Set.mem_singleton_iff.mp w
  exact ⟨_,.inl rfl,fun _ => rfl⟩

theorem reduce_model (s : Model b B) : Basis B := by
  refine ⟨s.eq,s.arithmetic,?_,?_⟩
  · intro P u
    refine Defined.close (u.reify s ⟨rfl,rfl,?_⟩) s
    rintro _ ⟨_,⟨⟨z,rfl⟩,_⟩,rfl⟩
    exact ⟨_,Term.const z,fun _ => rfl⟩
  intro I p a
  obtain ⟨E,h,_⟩ := unique_exists s I.wo (reify s a)
  refine ⟨E,fun i U => ?_⟩
  obtain ⟨H,l,r⟩ := h i
  have t : atStage B H = cut I (atStage B E) i := funext fun j => funext fun X => propext (l j X)
  exact (r U).trans (by rw [← t]; rfl)

#print axioms reduce_model
end Flat

end OneY.WeakTR.Source
