import OneYTruth.Gap.SetTreeApprox

/-! Solving the phase recursion in the second background. -/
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

namespace Process
variable {F : Rule a b I} (q : Process a b I T F)

theorem value {i : I} {g : Model A} (d : q.Approx g i) {j : I} (l : j ≤ i) (z) :
    q.Truth j z ↔ q.bits g j z :=
  ⟨fun ⟨_,t,w⟩ => (q.agree t d _ le_rfl l z).mp w,
    fun w => ⟨g,fun u h => d u (h.trans l),w⟩⟩

theorem correct {i : I} (d : q.Started i) (z) :
    q.Truth i z ↔ F i z (prev q.Truth i) := by
  obtain ⟨g,d⟩ := d
  have e : prev q.Truth i = prev (q.bits g) i :=
    prev_ext (fun _ l => q.value d l.le)
  rw [e,q.value d le_rfl]
  exact d _ le_rfl z

theorem total (i : I) : q.Started i := by
  by_contra n
  obtain ⟨j,e,r⟩ := q.track.min (P := fun x => ¬q.Started x)
    (fun _ l => (q.startedDef l).neg) ⟨i,n⟩
  let P (u : I) (z : Old (rel a b)) :=
    (u < j ∧ q.Truth u z) ∨ (u = j ∧ F j z (prev q.Truth j))
  obtain ⟨g,s⟩ := q.store q.truthDef
  have d : Predicate a b T P := by
    intro X Γ t z l w
    have h := q.track.const Γ j
    refine ((Test.bounded (q.track.less l h)).and (q.truthDef l w)).or
      ((Test.bounded (q.track.equal l h)).and ?_)
    rw [← s]
    exact q.applyStep (.const g) h w
  obtain ⟨h,t⟩ := q.store d
  have v (u : I) (l : u < j) (z) : q.bits h u z ↔ q.Truth u z := by
    rw [t]
    simp only [P,l,l.ne,true_and,false_and,or_false]
  refine e ⟨h,?_⟩
  intro u l z
  have eq : prev (q.bits h) u = prev q.Truth u :=
    prev_ext fun k a => v k (a.trans_le l)
  rw [eq]
  rcases l.lt_or_eq with m|rfl
  · exact (v u m z).trans (q.correct (not_not.mp (r u m)) z)
  rw [t]
  simp [P]

theorem solve : ∃ g, ∀ i z, q.bits g i z ↔ F i z (prev (q.bits g) i) := by
  obtain ⟨g,e⟩ := q.store q.truthDef
  exact ⟨g,by rw [e]; exact fun i => q.correct (q.total i)⟩

end Process

theorem Data.solves (p : Data a b) (k : ℕ) : SolvesPhase p.head k := by
  letI := numOrder p.head
  intro F rule
  have t := phaseTrack p k
  obtain ⟨d⟩ := t.tables p
  have l : ∀ {X : Type} {Γ : Set (X → Model A)} {g : X → Model A}
      {i : X → Phase p.head k} {z : X → Old (rel a b)},
      BoundedDef.Term Γ g → TermPhase p.head Γ i → Link a b Γ z →
        Test Γ (fun x => F (i x) (z x) (prev (d.bits (g x)) (i x))) := by
    intro X Γ g i z w u v
    refine Test.bounded (rule u v ?_)
    intro Y Δ π m j r l h
    exact (t.less l (u.comp π m)).and (d.read (w.comp π m) l h)
  obtain ⟨g,e⟩ := Process.solve (I := Phase p.head k) (F := F)
    (T := fun Γ i => TermPhase p.head Γ i) ⟨d,p,t,l⟩
  refine ⟨d.bits g,?_,e⟩
  intro X Γ π m i z l v
  exact d.read (.const g) l v

#print axioms Process.solve
#print axioms Data.solves

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
