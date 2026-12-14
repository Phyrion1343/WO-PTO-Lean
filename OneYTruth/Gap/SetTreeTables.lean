import OneYTruth.Gap.SetTreeVector

/-! Partial histories are actual constructible sets of ordered pairs.
The decoding relation has a bounded definition uniform in the history.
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

variable {T : Words A I} [LinearOrder I]

abbrev Table (a b : Obj A) (I : Type) := I → Old (rel a b) → Prop

def Predicate (a b : Obj A) (T : Words A I) (P : Table a b I) :=
  ∀ {X : Type} {Γ : Set (X → Model A)} {i : X → I} {z : X → Old (rel a b)},
    T Γ i → Link a b Γ z → Test Γ (fun x => P (i x) (z x))

structure Tables (a b : Obj A) (I : Type) (T : Words A I) where
  bits : Model A → Table a b I
  read : ∀ {X : Type} {Γ : Set (X → Model A)} {g : X → Model A} {i : X → I}
    {z : X → Old (rel a b)}, BoundedDef.Term Γ g → T Γ i → Link a b Γ z →
      BoundedDef.Def (rel a b) Γ (fun x => bits (g x) (i x) (z x))
  store : ∀ {P : Table a b I}, Predicate a b T P → ∃ g, bits g = P

theorem Track.tables (h : Track a b I T) (p : Data a b) : Nonempty (Tables a b I T) := by
  obtain ⟨c,m,u⟩ := h.code
  let e (z : I × Old (rel a b)) := (join (c z.1) z.2).val
  have encode {X : Type} {Γ : Set (X → Model A)} {f : X → Old (rel a b)} {i : X → I}
      {z : X → Old (rel a b)} (g : Link a b Γ f) (l : T Γ i) (r : Link a b Γ z) :
      BoundedDef.Def (rel a b) Γ (fun x => f x = join (c (i x)) (z x)) := by
    have v : BoundedDef.Def (rel a b) Γ
        (fun x => ∃ y, y = c (i x) ∧ f x = join y (z x)) := by
      refine exOld p ?_
      intro Y Δ π n y t
      exact (u (h.comp l n) t).and (joined (n.term g) t (n.term r))
    exact v.congr fun _ => by simp
  refine ⟨⟨fun g i z => mem (e (i,z)).val g.val,?_,?_⟩⟩
  · intro X Γ g i z v l r
    have t : BoundedDef.Def (rel a b) Γ (fun x =>
        ∃ f, f = join (c (i x)) (z x) ∧ Mem (rel a b) f.val (g x)) := by
      refine exOld p ?_
      intro Y Δ π n f q
      exact (encode q (h.comp l n) (n.term r)).and (BoundedDef.Def.mem q (n.term v))
    exact t.congr fun _ => by simp only [exists_eq_left]; rfl
  intro P d
  have q : Test {e} (fun v => ∃ i z, join (c v.1) v.2 = join (c i) z ∧ P i z) := by
    refine h.some ?_
    intro Y Δ π n i l
    refine someOld p ?_
    intro Z Θ ρ w z r
    have t : Link a b Θ (fun u => join (c (π (ρ u)).1) (π (ρ u)).2) :=
      (n.trans w) e rfl
    exact (Test.bounded (encode t (h.comp l w) r)).and (d (h.comp l w) r)
  have r : Test {e} (fun v => P v.1 v.2) := by
    refine q.congr ?_
    rintro ⟨i,z⟩
    constructor
    · rintro ⟨j,w,l,s⟩
      obtain ⟨r,t⟩ := split l
      exact (m r).symm ▸ t.symm ▸ s
    intro s
    exact ⟨i,z,rfl,s⟩
  obtain ⟨g,w⟩ := r.separate p.head.carrier (fun _ => (p.head.old _).mp (join _ _).property)
  exact ⟨g,funext fun i => funext fun z => propext (w (i,z))⟩

#print axioms Track.tables

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
