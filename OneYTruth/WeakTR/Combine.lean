import OneYTruth.WeakTR.Sum

/-! Combining sealed class recursions. The second declaration receives the whole first output. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

abbrev Rule (N R : Type) := Cl N R → Cl N R
abbrev Param (N R : Type) := Cl N R → Rule N R

def cut (I : Index B) (H : Cl N R) (i : N) : Cl N R :=
  fun j U => I.inDom j ∧ I.lt j i ∧ H j U

def Solves (I : Index B) (p : Rule N R) (E : Cl N R) :=
  ∀ i U, E i U ↔ I.inDom i ∧ p (cut I E i) i U

def pull (f : N → N) (E : Cl N R) : Cl N R := fun i => E (f i)

def combine (f g : N → N) (p : Rule N R) (q : Param N R) : Rule N R :=
  fun H k X =>
    (∃ i, f i = k ∧ p (pull f H) i X) ∨
    (∃ i, g i = k ∧ q (pull f H) (pull g H) i X)

variable {I J K : Index B} {f g : N → N} {p : Rule N R} {q : Param N R}
  {E F G : Cl N R}

theorem pull_cut (m : ∀ i, K.inDom (f i) ↔ I.inDom i)
    (l : ∀ i j, K.lt (f i) (f j) ↔ I.lt i j) (E : Cl N R) (i) :
    pull f (cut K E (f i)) = cut I (pull f E) i := by
  funext j U
  simp only [pull,cut,m,l]

theorem pull_prior (h : Sums I J K f g) {t : Rule N R} (sol : Solves K t E) (i) :
    pull f (cut K E (g i)) = pull f E := by
  funext j U
  apply propext
  exact ⟨fun a => a.2.2,fun a => ⟨((sol _ _).mp a).1,h.across _ _,a⟩⟩

theorem split (h : Sums I J K f g) (a : Injective f) (b : Injective g)
    (e : ∀ i j, f i ≠ g j) (sol : Solves K (combine f g p q) E) :
    Solves I p (pull f E) ∧ Solves J (q (pull f E)) (pull g E) := by
  constructor
  · intro i U
    change E _ _ ↔ _
    rw [sol,h.left,combine,pull_cut h.left h.first]
    simp [a.eq_iff,show ∀ i j, g j ≠ f i from fun i j => (e i j).symm]
  intro i U
  change E _ _ ↔ _
  rw [sol,h.right,combine,pull_cut h.right h.last,pull_prior h sol]
  simp [b.eq_iff,e]

theorem Solves.unique (a : Solves I p E) (b : Solves I p F)
    (d : B.sets (fun i => ¬∀ U, E i U ↔ F i U)) : E = F := by
  have step (i) (prev : ∀ j, I.inDom j → I.lt j i → ∀ U, E j U ↔ F j U) (U) :
      E i U ↔ F i U := by
    have e : cut I E i = cut I F i := by
      funext j V
      exact propext (and_congr_right fun u => and_congr_right fun v => prev j u v V)
    rw [a,b,e]
  have agree (i) (h : I.inDom i) : ∀ U, E i U ↔ F i U := by
    by_contra n
    obtain ⟨j,_,t,l⟩ := minimum I.wo.2 d ⟨i,h,n⟩
    exact t (step j (fun k u v => Classical.byContradiction (l k u v)))
  exact funext fun i => funext fun U => propext (step i (fun j m _ => agree j m) U)

theorem project (h : Sums I J K f g) (a : Injective f) (b : Injective g)
    (e : ∀ i j, f i ≠ g j) (old : Solves I p F) (sol : Solves K (combine f g p q) E)
    (d : B.sets (fun i => ¬∀ U, pull f E i U ↔ F i U)) :
    pull f E = F ∧ Solves J (q F) (pull g E) := by
  obtain ⟨l,r⟩ := split h a b e sol
  have t := l.unique old d
  exact ⟨t,t ▸ r⟩

#print axioms project
end Flat

end OneY.WeakTR.Source
