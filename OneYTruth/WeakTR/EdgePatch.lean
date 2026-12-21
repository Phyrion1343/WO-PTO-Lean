import OneYTruth.WeakTR.Stitch

/-! Three sources for a transported edge. The old suffix may include a frozen sender. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

/-- An index assigned the old label at position j. -/
def Retains (c u : Obj A) (P₀ : Obj A → Obj A) (x j : Obj A) :=
  (mem x c ∧ x = j) ∨ (¬mem x u ∧ P₀ x = j)

def Recovered (T : Obj A → Obj A → Obj A → Prop)
    (b c u v₀ : Obj A) (P₀ : Obj A → Obj A) (a x y : Obj A) :=
  (mem y u ∧ T a x y) ∨
  (∃ j h l k, T j h l ∧ Retains c u P₀ x h ∧ Retains c u P₀ y l ∧
    Retains c u P₀ k j ∧ Through k v₀ ∧ Through a k) ∨
  (T a x u ∧ mem a b ∧
    (Retains c u P₀ y c ∨ ∃ q l k, T q c l ∧ Retains c u P₀ y l ∧
      Retains c u P₀ k q ∧ Through k v₀ ∧ Through a k))

def Trace (T : Obj A → Obj A → Obj A → Prop) (u : Obj A) :=
  ∀ a x y, T a x y → Through a x ∧ mem x y ∧ Through y u

def Draws (s : Source.Model true B) (T : Obj A → Obj A → Obj A → Prop)
    (u : Obj A) (F : Obj A → Obj A) :=
  Asc F u ∧ ∀ a x y, T a x y → (language s A).edge (F a) (F x) (F y)

variable (r₀ : Shift c u v₀ P₀) (ord₀ : IsOrd u)
  (cu : mem c u) (asc₀ : Asc F u) (k₀ : Reply s u (F b) (F c) (F u) F G)

include ord₀ cu asc₀ k₀ in
theorem Retains.eval (e : Retains c u P₀ x j) :
    stitch u F G P₀ x = F j := by
  rcases e with ⟨a,rfl⟩|⟨a,rfl⟩
  · have m : mem x u := ord₀.1 _ cu _ a
    rw [stitch,if_pos m,k₀.pins _ m (asc₀.inc _ _ a (.inl cu))]
  rw [stitch,if_neg a]

include r₀ ord₀ cu asc₀ k₀ in
theorem Retains.mono (e : Retains c u P₀ x j) (y : Through x v₀) (r : Through i x) :
    Through (stitch u F G P₀ i) (F j) := by
  have z := (r₀.stitched s asc₀ k₀ ord₀).mono r y
  rw [e.eval s ord₀ cu asc₀ k₀] at z
  exact z


include r₀ ord₀ cu k₀ in
theorem Shift.lift (e : Trace T u) (d : Draws s T u F) (pay : T b c u)
    (e' : Trace I v₀) (src : ∀ a x y, I a x y → Recovered T b c u v₀ P₀ a x y) :
    Draws s I v₀ (stitch u F G P₀) := by
  have asc₀ := d.1
  have a₀ := r₀.stitched s asc₀ k₀ ord₀
  refine ⟨a₀,?_⟩
  intro a x y new
  obtain ⟨ax,xy,yv⟩ := e' _ _ _ new
  have oy := a₀.ordAt yv
  rcases src _ _ _ new with ⟨yu,p⟩|⟨j,f,g,r,t,m,n,o,v,w⟩|⟨t,m,z⟩
  · have xu : mem x u := ord₀.1 _ yu _ xy
    have au : mem a u := by
      rcases ax with lt|rfl
      · exact ord₀.1 _ xu _ lt
      exact xu
    rw [stitch,if_pos au,
      stitch,if_pos xu,stitch,if_pos yu]
    exact k₀.inner _ _ _ au
      xu yu (d.2 _ _ _ p)
  · have p := o.mono s r₀ ord₀ cu asc₀ k₀ v w
    rw [m.eval s ord₀ cu asc₀ k₀,n.eval s ord₀ cu asc₀ k₀]
    exact weaken s (asc₀.ordAt (e _ _ _ t).2.2) (d.2 _ _ _ t) p
  have xu := (e _ _ _ t).2.1
  have au : mem a u := by
    rcases (e _ _ _ t).1 with z|rfl
    · exact ord₀.1 _ xu _ z
    exact xu
  have bc := (e _ _ _ pay).1
  have bu : mem b u := by
    rcases bc with z|rfl
    · exact ord₀.1 _ cu _ z
    exact cu
  have c₁ := (asc₀.mono (e _ _ _ pay).1 (.inl cu)).down
    (asc₀.ordAt (.inl cu)) (asc₀.inc _ _ m (.inl bu))
  have ru : stitch u F G P₀ a = G a := if_pos au
  have rx : stitch u F G P₀ x = G x := if_pos xu
  rw [ru,rx]
  refine k₀.seam s au xu (asc₀.inc _ _ m (.inl bu)) c₁ (d.2 _ _ _ t) oy ?_
  rcases z with z|⟨q,j,w,f,g,p,yw,aw⟩
  · exact .inl (z.eval s ord₀ cu asc₀ k₀)
  have z := p.mono s r₀ ord₀ cu asc₀ k₀ yw aw
  rw [ru] at z
  exact .inr ⟨_,by rw [g.eval s ord₀ cu asc₀ k₀]; exact d.2 _ _ _ f,z⟩

#print axioms Shift.lift
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
