import OneYTruth.Gap.SetTreeSecond

/-!
# Quantification over represented sorts in the second background

The *only* unbounded quantifier used here ranges over constructible
sets. Contexts use the same variables and parameters as bounded
definitions.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem

namespace SecondCase
open Thin.HeadClock Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {Γ : Set (X → Model A)} {Δ : Set (Y → Model A)} {Θ : Set (Z → Model A)}
  {I J : Type} {a b : Obj A} {P Q : X → Prop} {p : Data a b}
  {π : Y → X} {ρ : Z → Y} {k n : ℕ}

def Test (Γ : Set (X → Model A)) (P : X → Prop) :=
  ∃ φ, Matrix false φ ∧ ∃ σ : ℕ → X → Model A, (∀ i, BoundedDef.Term Γ (σ i)) ∧
    ∀ x, On L (fun i => (σ i x).val) φ ↔ P x

def Env (Γ : Set (X → Model A)) : Set (X → Obj A) :=
  Set.range fun f : Γ => Subtype.val ∘ f.val

theorem test_iff : Test Γ P ↔ Def (Env Γ) P := by
  constructor
  · rintro ⟨φ,h,σ,e,t⟩
    refine ⟨φ,h,fun i x => (σ i x).val,?_,t⟩
    intro i
    refine ⟨fun x => (σ i x).property,?_⟩
    rcases e i with m|⟨u,m⟩
    · exact .inl ⟨⟨_,m⟩,rfl⟩
    exact .inr ⟨_,u.property,fun x => congrArg Subtype.val (m x)⟩
  rintro ⟨φ,h,σ,e,t⟩
  refine ⟨φ,h,fun i x => ⟨_,(e i).inside x⟩,?_,t⟩
  intro i
  rcases (e i).term with ⟨f,m⟩|⟨u,l,m⟩
  · left
    have q : (fun x => (⟨_,(e i).inside x⟩ : Model A)) = f.val :=
      funext fun x => Subtype.ext (congrFun m.symm x)
    dsimp only
    rw [q]
    exact f.property
  exact .inr ⟨⟨_,l⟩,fun x => Subtype.ext (m x)⟩

def Inc (Δ : Set (Y → Model A)) (Γ : Set (X → Model A)) (π : Y → X) :=
  ∀ t ∈ Γ, BoundedDef.Term Δ (t ∘ π)

theorem Inc.term {f : X → Model A} (m : Inc Δ Γ π) (h : BoundedDef.Term Γ f) :
    BoundedDef.Term Δ (f ∘ π) := h.comp π m

theorem Inc.trans (m : Inc Δ Γ π) (n : Inc Θ Δ ρ) : Inc Θ Γ (π ∘ ρ) :=
  fun _ h => n.term (m _ h)

theorem Inc.fst (Γ : Set (X → Model A)) (c : I → Model A) :
    Inc (BoundedDef.up Γ c) Γ Prod.fst :=
  fun _ h => BoundedDef.Term.fst (.inl h) c

theorem Test.comp (q : Test Γ P) (m : Inc Δ Γ π) : Test Δ (P ∘ π) := by
  obtain ⟨p,h,e,d,t⟩ := q
  exact ⟨p,h,fun i => e i ∘ π,fun i => m.term (d i),fun y => t _⟩

theorem Test.congr (q : Test Γ P) (e : ∀ x, P x ↔ Q x) : Test Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ q

theorem Test.neg (q : Test Γ P) : Test Γ (fun x => ¬P x) := test_iff.mpr (test_iff.mp q).neg

theorem Test.and (q : Test Γ P) (r : Test Γ Q) : Test Γ (fun x => P x ∧ Q x) :=
  test_iff.mpr ((test_iff.mp q).and (test_iff.mp r))

theorem Test.or (q : Test Γ P) (r : Test Γ Q) : Test Γ (fun x => P x ∨ Q x) :=
  test_iff.mpr ((test_iff.mp q).or (test_iff.mp r))

theorem Test.imp (q : Test Γ P) (r : Test Γ Q) : Test Γ (fun x => P x → Q x) :=
  test_iff.mpr ((test_iff.mp q).imp (test_iff.mp r))

theorem Test.iff (q : Test Γ P) (r : Test Γ Q) : Test Γ (fun x => P x ↔ Q x) :=
  test_iff.mpr ((test_iff.mp q).iff (test_iff.mp r))

theorem Test.bounded (q : BoundedDef.Def (rel a b) Γ P) : Test Γ P := by
  obtain ⟨φ,h,e,d,t⟩ := q
  refine ⟨φ,wide h,e,d,fun x => ?_⟩
  exact (on_real (M := L) (wide h) (fun i => e i x) (fun _ _ => False)).trans
    ((pure (a := a) (b := b) h _ _).symm.trans (t x))

theorem liftTerm {f : X → Model A} (h : BoundedDef.Term Γ f) :
    Term (Env Γ) (Subtype.val ∘ f) := by
  refine ⟨fun x => (f x).property,?_⟩
  rcases h with m|⟨u,m⟩
  · exact .inl ⟨⟨_,m⟩,rfl⟩
  exact .inr ⟨_,u.property,fun x => congrArg Subtype.val (m x)⟩

theorem Test.mem {f g : X → Model A} (h : BoundedDef.Term Γ f) (l : BoundedDef.Term Γ g) :
    Test Γ (fun x => SetTree.mem (f x).val (g x).val) :=
  test_iff.mpr (Def.mem (liftTerm h) (liftTerm l))

theorem Test.eq {f g : X → Model A} (h : BoundedDef.Term Γ f) (l : BoundedDef.Term Γ g) :
    Test Γ (fun x => f x = g x) :=
  test_iff.mpr ((Def.eq (liftTerm h) (liftTerm l)).congr fun _ => Subtype.val_inj)

theorem Test.existsL {P : X → Model A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → Model A, BoundedDef.Term Δ y → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∃ y, P x y) := by
  have h := test_iff.mp (d Prod.fst (Inc.fst Γ id) _ (BoundedDef.Term.snd Γ id))
  refine test_iff.mpr (Def.ex (S := fun z => P z.1 z.2) ?_)
  have eq : Env (BoundedDef.up Γ id) ⊆ up (Env Γ) := by
    rintro _ ⟨⟨_,e|⟨t,rfl⟩⟩,rfl⟩
    · subst_vars
      exact .inl rfl
    exact .inr ⟨⟨_,⟨t,rfl⟩⟩,rfl⟩
  refine h.comp (π := id) ?_
  intro f u
  exact ⟨u.inside,u.term.imp (fun h => eq h) id⟩

theorem Test.allL {P : X → Model A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → Model A, BoundedDef.Term Δ y → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∀ y, P x y) :=
  (existsL (P := fun x y => ¬P x y) (fun π m y t => (d π m y t).neg)).neg.congr fun _ => by simp

theorem Test.byCode {P : X → I → Prop} {c : I → Model A}
    (t : Model A) (bd : ∀ v, SetTree.mem v t.val ↔ ∃ i, (c i).val = v)
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → I, BoundedDef.Term Δ (c ∘ y) → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∃ y, P x y) := by
  classical
  obtain ⟨φ,h,σ,e,k⟩ := d Prod.fst (Inc.fst Γ c) Prod.snd (BoundedDef.Term.snd Γ c)
  choose g l using fun i => (e i).split t
  let use := fun i => σ i = fun z => c z.2
  let τ (i : ℕ) (z : X × Model A) := if use i then z.2 else g i z.1
  have a : Test (BoundedDef.up Γ id) (fun z : X × Model A =>
      On L (fun i => (τ i z).val) φ) := by
    refine ⟨φ,h,τ,?_,fun _ => Iff.rfl⟩
    intro i
    unfold τ
    by_cases u : use i
    · simp only [u,if_true]; exact BoundedDef.Term.snd Γ id
    simp only [u,if_false]
    exact ((l i).elim And.left And.left).fst _
  have b : Test Γ (fun x => ∃ v : Model A, SetTree.mem v.val t.val ∧ On L (fun i => (τ i (x,v)).val) φ) := by
    refine Test.existsL ?_
    intro Y Δ π m v u
    refine (Test.mem u (.const t)).and (a.comp (π := fun y => (π y,v y)) ?_)
    rintro _ (rfl|⟨f,rfl⟩)
    · exact u
    exact m _ f.property
  refine b.congr fun x => ?_
  have eq (i y) : τ i (x,c y) = σ i (x,y) := by
    unfold τ use
    split
    · next p => exact (congrFun p (x,y)).symm
    next p => exact (congrFun ((l i).resolve_right fun h => p h.2).2 (x,y)).symm
  constructor
  · rintro ⟨v,m,q⟩
    obtain ⟨i,w⟩ := (bd _).mp m
    obtain rfl : c i = v := Subtype.ext w
    exact ⟨i,(k _).mp (by simpa only [eq] using q)⟩
  rintro ⟨i,s⟩
  exact ⟨c i,(bd _).mpr ⟨_,rfl⟩,by simpa only [eq] using (k (x,i)).mpr s⟩


theorem Test.separate {e : I → Model A} {P : I → Prop} (d : Test {e} P)
    (t : Model A) (bd : ∀ i, SetTree.mem (e i).val t.val) :
    ∃ u : Model A, ∀ i, SetTree.mem (e i).val u.val ↔ P i := by
  classical
  obtain ⟨φ,h,σ,l,k⟩ := d
  have split (i) : ∃ w, σ i = e ∨ ∀ x, σ i x = w := by
    rcases l i with h|⟨v,h⟩
    · exact ⟨t,.inl h⟩
    exact ⟨_,.inr h⟩
  choose w p using split
  have u : Unary (fun x => On L (fun i => if σ i = e then x else (w i).val) φ) := by
    intro X Γ x h'
    refine ⟨φ,h,fun i => if σ i = e then x else fun _ => (w i).val,?_,?_⟩
    · intro i
      dsimp only
      split
      · exact h'
      exact Term.const (w i).property
    intro a
    apply on_congr h
    intro i _
    dsimp only
    split <;> rfl
  obtain ⟨s,o,q⟩ := u.separate t.property
  refine ⟨⟨_,o⟩,fun i => (q _).trans ((and_iff_right (bd i)).trans ?_)⟩
  refine Iff.trans ?_ (k i)
  apply on_congr h
  intro j _
  split
  · next w => rw [w]
  next t => exact congrArg Subtype.val (((p j).resolve_left t) i).symm

#print axioms Test.byCode
#print axioms Test.separate

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
