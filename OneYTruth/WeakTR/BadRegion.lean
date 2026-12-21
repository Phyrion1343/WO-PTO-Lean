import OneYTruth.WeakTR.BadPath

/-! The bad positions form the greatest definable region with a continuing move. A single witness-closed domain suffices at every position in it. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

def Persists (J : Class₂ A) (P : Obj A → Prop) :=
  ∀ x, P x → ∃ y, J x y ∧ P y

variable {S : Obj A → Prop}

theorem bad_of_persists (d : WRel J) (p : Wide S) (r : Persists J S)
    (a : S x) : Bad J x := by
  let K (x y : Obj A) := S x → J x y ∧ S y
  have k : WRel K := fun h v => (p h).imp ((d h v).and (p v))
  have t (z) : ∃ u, K z u := by
    by_cases h : S z
    · obtain ⟨v,w⟩ := r z h
      exact ⟨v,fun _ => w⟩
    exact ⟨z,fun u => (h u).elim⟩
  obtain ⟨F,c,z,h⟩ := dep s (J:=K) k t x
  have u := along s (Q:=S) c p (z.symm ▸ a) (fun i g => (h i g).2)
  exact ⟨F,c,z,fun i => (h i (u i)).1⟩

theorem Bad.iff_step (d : WRel J) :
    Bad J x ↔ ∃ y, J x y ∧ Bad J y := by
  refine ⟨Bad.move s,?_⟩
  let P (z : Obj A) := ∃ y, J z y ∧ Bad J y
  have p : Wide P := by
    intro X Γ z a
    refine exObj s ?_
    intro Y Δ π m y b
    exact (d (a.comp (m.ground B)) b).and (Bad.wide s (J:=J) d b)
  apply bad_of_persists s (S:=P) (J:=J) d p
  rintro z ⟨y,u,h⟩
  exact ⟨y,u,h.move s⟩

def within (J : Class₂ A) (b x y : Obj A) := mem x b ∧ mem y b ∧ J x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bad.mono (p : Bad J x) (e : ∀ u v, J u v → K u v) : Bad K x := by
  obtain ⟨F,h,a,b⟩ := p
  exact ⟨F,h,a,fun i => e _ _ (b i)⟩

theorem freeze (d : WRel J) (a : Obj A) :
    ∃ b, SetTree.Closed b ∧ mem a b ∧ ∀ x, mem x b → (Bad J x ↔ Bad (within J b) x) := by
  let K (x y : Obj A) := J x y ∧ Bad J y
  have k : WRel K := fun l m => (d l m).and (Bad.wide s (J:=J) d m)
  obtain ⟨b,h,t,w⟩ := hull s (J:=K) k a
  refine ⟨b,h,t,fun x m => ⟨fun u => ?_,fun z => z.mono (fun _ _ e => e.2.2)⟩⟩
  let P (x : Obj A) := mem x b ∧ Bad J x
  have p : Wide P := fun l => (Defined.arithmetic s (l.mem (.const _ _))).and (Bad.wide s (J:=J) d l)
  have e : WRel (within J b) := fun l m => (Defined.arithmetic s (l.mem (.const _ _))).and
    ((Defined.arithmetic s (m.mem (.const _ _))).and (d l m))
  refine bad_of_persists s (J:=within J b) (S:=P) e p ?_ ⟨m,u⟩
  rintro z ⟨l,r⟩
  obtain ⟨y,t,q,v⟩ := w _ l (r.move s)
  exact ⟨y,⟨l,t,q⟩,t,v⟩

#print axioms freeze
end Play
end Countable
end Inner

end OneY.WeakTR.Source
