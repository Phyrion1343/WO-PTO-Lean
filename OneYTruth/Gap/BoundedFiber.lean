import OneYTruth.Gap.BoundedCalc

/-!
# Quantifying over variable arities

The variables may be restricted to an externally described dependent
family provided its image is bounded-definable. All uses below quantify
over an internal interval or a fixed-length vector of such indices.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

def Pull (Γ : Set (X → U)) (π : Y → X) : Set (Y → U) :=
  Set.range fun t : Γ => t.val ∘ π

theorem Term.pull {f : X → U} (h : Term Γ f) (π : Y → X) : Term (Pull Γ π) (f ∘ π) :=
  h.comp π (fun t e => .inl ⟨⟨t,e⟩,rfl⟩)

theorem Def.image (π : Y → X) (adm : Def V Γ (fun x => ∃ y, π y = x))
    {P : Y → Prop} (p : Def V (Pull Γ π) P) :
    Def V Γ (fun x => ∃ y, π y = x ∧ P y) := by
  obtain ⟨φ,m,e,h,t⟩ := p
  have lift (i : ℕ) : ∃ d, Term Γ d ∧ e i = d ∘ π := by
    rcases h i with ⟨d,k⟩|⟨u,k⟩
    · exact ⟨d.val,.inl d.property,k.symm⟩
    exact ⟨_,Term.const u,funext k⟩
  choose d obs eq using lift
  have read (y : Y) : EdgeCode.Sat V φ (fun i => d i (π y)) ↔ P y := by
    simpa only [eq,comp_apply] using t y
  apply (adm.and (Def.apply m d obs)).congr
  intro x
  constructor
  · rintro ⟨⟨y,rfl⟩,s⟩; exact ⟨y,rfl,(read _).mp s⟩
  rintro ⟨y,rfl,s⟩; exact ⟨⟨y,rfl⟩,(read _).mpr s⟩

def Map (Δ : Set (Y → U)) (Γ : Set (X → U)) (π : Y → X) :=
  ∀ t ∈ Γ, Term Δ (t ∘ π)

namespace Map
variable {π : Y → X} {ρ : Z → Y} {Θ : Set (Z → U)}

theorem term (m : Map Δ Γ π) {t : X → U} (h : Term Γ t) : Term Δ (t ∘ π) := h.comp π m
theorem num (m : Map Δ Γ π) {f : X → Num V} (p : Calc H Γ f) : Calc H Δ (f ∘ π) := p.comp π m
theorem point (m : Map Δ Γ π) {f : X → Axis H} (p : Point H Γ f) :
    Point H Δ (f ∘ π) := p.comp π m
theorem trans (m : Map Δ Γ π) (n : Map Θ Δ ρ) : Map Θ Γ (π ∘ ρ) :=
  fun _ l => n.term (m _ l)
theorem fst (Γ : Set (X → U)) (e : Y → U) : Map (up Γ e) Γ Prod.fst :=
  fun t l => (show Term Γ t from .inl l).fst _
theorem pull (Γ : Set (X → U)) (π : Y → X) : Map (Pull Γ π) Γ π :=
  fun t l => (show Term Γ t from .inl l).pull _
theorem refl (Γ : Set (X → U)) : Map Γ Γ id := fun _ h => .inl h
end Map

namespace Def
variable {b : U}

theorem exFiber {F : X → Type} {e : Y → U}
    (bound : ∀ v, Mem V v b ↔ ∃ y, e y = v)
    (f : ∀ x, F x → Y) (adm : Def V (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, F x → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : ∀ z, F (π z), Term Θ (fun z => e (f (π z) (y z))) →
      Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∃ y, P x y) := by
  let ρ := fun z : Sigma F => (z.1,f z.1 z.2)
  have ok : Def V (up Γ e) (fun z => ∃ y, ρ y = z) := by
    apply adm.congr
    rintro ⟨x,y⟩
    constructor
    · exact fun ⟨i,eq⟩ => ⟨⟨x,i⟩,Prod.ext rfl eq⟩
    rintro ⟨⟨x,i⟩,e⟩
    cases e
    exact ⟨i,rfl⟩
  have m := Map.pull (up Γ e) ρ
  have a := p Sigma.fst ((Map.fst Γ e).trans m) Sigma.snd (m.term (Term.snd _ _))
  apply ((image ρ ok a).ex bound).congr
  intro x
  constructor
  · rintro ⟨y,⟨x,i⟩,eq,h⟩
    cases eq
    exact ⟨i,h⟩
  exact fun ⟨i,h⟩ => ⟨_,⟨x,i⟩,rfl,h⟩

theorem allFiber {F : X → Type} {e : Y → U}
    (bound : ∀ v, Mem V v b ↔ ∃ y, e y = v)
    (f : ∀ x, F x → Y) (adm : Def V (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, F x → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : ∀ z, F (π z), Term Θ (fun z => e (f (π z) (y z))) →
      Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (exFiber bound f adm (P := fun x y => ¬P x y) fun π m y l => (p π m y l).neg).neg.congr
    fun _ => by simp

theorem vectors {F : X → Type} {e : Y → U}
    (bound : ∀ v, Mem V v b ↔ ∃ y, e y = v)
    (f : ∀ x, F x → Y) (adm : Def V (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, (Fin k → F x) → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : ∀ z, Fin k → F (π z), (∀ i, Term Θ (fun z => e (f (π z) (y z i)))) →
      Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) := by
  induction k generalizing X with
  | zero =>
    apply (p id (Map.refl Γ) (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr
    exact fun x => ⟨fun h y => Subsingleton.elim (Fin.elim0 : Fin 0 → F x) y ▸ h,
      fun h => h _⟩
  | succ k ih =>
    have step : Def V Γ (fun x => ∀ i, ∀ t : Fin k → F x, P x (Fin.cons i t)) := by
      refine allFiber bound f adm ?_
      intro Z Θ π m i l
      have ad : Def V (up Θ e) (fun z => ∃ y, f (π z.1) y = z.2) := by
        refine adm.comp (fun z : Z × Y => (π z.1,z.2)) ?_
        rintro _ (rfl|⟨t,rfl⟩)
        · exact Term.snd _ _
        exact (m _ t.property).fst _
      refine ih (fun z => f (π z)) ad ?_
      intro W Λ ρ n y d
      refine p (π ∘ ρ) (m.trans n) (fun w => Fin.cons (i (ρ w)) (y w)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact n.term l
      | succ j => simp only [Fin.cons_succ]; exact d j
    refine step.congr fun x => ⟨fun h t => ?_,fun h _ _ => h _⟩
    simpa only [Fin.cons_self_tail] using h (t 0) (Fin.tail t)

end Def
#print axioms Def.vectors
end OmegaY.PTO.Gap.Thin.BoundedDef
