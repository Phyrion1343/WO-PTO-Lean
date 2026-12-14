import OneYTruth.Gap.SetTreeTables

/-! Initial segments of the recursion are definable over L.
The first disagreement argument uses definable minimization only.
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

abbrev Rule (a b : Obj A) (I : Type) := I → Old (rel a b) → Table a b I → Prop

structure Process (a b : Obj A) (I : Type) [LinearOrder I] (T : Words A I) (F : Rule a b I)
    extends Tables a b I T where
  data : Data a b
  track : Track a b I T
  applyStep : ∀ {X : Type} {Γ : Set (X → Model A)} {g : X → Model A} {i : X → I}
    {z : X → Old (rel a b)}, BoundedDef.Term Γ g → T Γ i → Link a b Γ z →
      Test Γ (fun x => F (i x) (z x) (prev (bits (g x)) (i x)))

theorem Track.all (h : Track a b I T) {P : X → I → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → I, T Δ y → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∀ y, P x y) :=
  (h.some (P := fun x y => ¬P x y) (fun π m y t => (d π m y t).neg)).neg.congr fun _ => by simp

theorem allOld (p : Data a b) {P : X → Old (rel a b) → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → Old (rel a b), Link a b Δ y → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∀ y, P x y) :=
  (someOld p (P := fun x y => ¬P x y) (fun π m y t => (d π m y t).neg)).neg.congr fun _ => by simp

theorem Track.le (h : Track a b I T) {i j : X → I} (l : T Γ i) (r : T Γ j) :
    Test Γ (fun x => i x ≤ j x) :=
  (Test.bounded (h.less r l)).neg.congr fun _ => not_lt

theorem prev_ext {B C : I → Z → Prop} {i : I} (e : ∀ j, j < i → ∀ z, B j z ↔ C j z) :
    prev B i = prev C i := by
  funext j z
  apply propext
  unfold prev
  exact ⟨fun ⟨l,r⟩ => ⟨l,(e _ l _).mp r⟩,fun ⟨l,r⟩ => ⟨l,(e _ l _).mpr r⟩⟩

namespace Process
variable {F : Rule a b I} (q : Process a b I T F)

def Approx (g : Model A) (i : I) :=
  ∀ j, j ≤ i → ∀ z, q.bits g j z ↔ F j z (prev (q.bits g) j)

def Started (i : I) := ∃ g, q.Approx g i

def Truth (i : I) (z : Old (rel a b)) := ∃ g, q.Approx g i ∧ q.bits g i z

theorem approxDef {g : X → Model A} {i : X → I} (t : BoundedDef.Term Γ g) (l : T Γ i) :
    Test Γ (fun x => q.Approx (g x) (i x)) := by
  refine q.track.all ?_
  intro Y Δ π m j r
  refine (q.track.le r (q.track.comp l m)).imp (allOld q.data ?_)
  intro Z Θ ρ n z f
  have u := (m.trans n).term t
  have w := q.track.comp r n
  exact (Test.bounded (q.read u w f)).iff (q.applyStep u w f)

theorem startedDef {i : X → I} (l : T Γ i) : Test Γ (fun x => q.Started (i x)) := by
  refine Test.existsL ?_
  intro Y Δ π m g t
  exact q.approxDef t (q.track.comp l m)

theorem truthDef : Predicate a b T q.Truth := by
  intro X Γ i z l r
  refine Test.existsL ?_
  intro Y Δ π m g t
  have w := q.track.comp l m
  exact (q.approxDef t w).and (Test.bounded (q.read t w (m.term r)))

theorem agree {g h : Model A} {i j : I} (u : q.Approx g i) (v : q.Approx h j)
    (t : I) (e : t ≤ i) (f : t ≤ j) (z : Old (rel a b)) :
    q.bits g t z ↔ q.bits h t z := by
  by_contra d
  let P k := k ≤ i ∧ k ≤ j ∧ ∃ z, ¬(q.bits g k z ↔ q.bits h k z)
  have defn : ∀ {X : Type} {Γ : Set (X → Model A)} (k : X → I),
      T Γ k → Test Γ (fun x => P (k x)) := by
    intro X Γ k l
    refine (q.track.le l (q.track.const Γ i)).and
      ((q.track.le l (q.track.const Γ j)).and (someOld q.data ?_))
    intro Y Δ π m y a'
    have w := q.track.comp l m
    exact ((Test.bounded (q.read (.const g) w a')).iff
      (Test.bounded (q.read (.const h) w a'))).neg
  obtain ⟨k,⟨a',b',x,n⟩,m⟩ := q.track.min defn ⟨t,e,f,z,d⟩
  have s : prev (q.bits g) k = prev (q.bits h) k := by
    refine prev_ext ?_
    intro l r y
    by_contra l'
    exact m l r ⟨r.le.trans a',r.le.trans b',y,l'⟩
  exact n ((u k a' x).trans (s.symm ▸ (v k b' x).symm))

#print axioms agree

end Process

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
