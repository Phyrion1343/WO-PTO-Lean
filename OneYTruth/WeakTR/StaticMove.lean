import OneYTruth.WeakTR.StaticStitch

/-! The first leg may be requested at a smaller price than the original edge. The other leg only needs to dominate the new cost. -/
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

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

structure Bill (C P₁ : Obj A → Obj A) (u : Obj A) : Prop where
  map : MapDef P₁
  below : ∀ x, mem x u → Through (P₁ (pair x u)) (C (pair x u))
  fields : ∀ x y, mem x y → mem y u → P₁ (pair x y) = C (pair x y)

/-- The actual price used for each seam is allowed to be strictly
    smaller than both the incoming edge and the paying charge. -/
def Recover (J : Class₂ A) (C P₀ P₁ : Obj A → Obj A) (c u x y j : Obj A) :=
  (mem y u ∧ J x y ∧ Through j (C (pair x y))) ∨
  (∃ h l, J h l ∧ Retains c u P₀ x h ∧ Retains c u P₀ y l ∧ Through j (C (pair h l))) ∨
  (J x u ∧ Through j (P₁ (pair x u)) ∧ mem (P₁ (pair x u)) (C (pair c u)) ∧
    (Retains c u P₀ y c ∨ ∃ l, J c l ∧ Retains c u P₀ y l ∧ Through j (C (pair c l))))

theorem paid (n : N) (u₀ : u = num A (A.raw.S n))
    (r : StaticDraw s u D₀ J C F) (p : Shape u J) (q : Shape v₀ K)
    (pay : J c u) (m : Shift c u v₀ P₀) (bill : Bill C P₁ u)
    (b : ∀ t, mem (P₁ t) D₀)
    (w : ∀ x y, K x y → Recover J C P₀ P₁ c u x y (R₀ (pair x y))) :
    ∃ H, StaticDraw s v₀ D₀ K R₀ H ∧ H v₀ = F u := by
  have cu := (p.2 _ _ pay).1
  obtain ⟨G,l⟩ := reflect_square s n u₀ cu r.1 bill.map b (r.2 _ _ pay)
  have a := joined s l r.1 m p.1
  refine ⟨_,⟨a,?_⟩,m.endAt⟩
  intro x y t
  have oy := a.toAsc.ordAt (q.2 _ _ t).2
  rcases w _ _ t with ⟨yu,e,z⟩|⟨h,j,e,w₁,w₂,z⟩|⟨e,z,k,leg⟩
  · have xy := (p.2 _ _ e).1
    have xu : mem x u := p.1.1 _ yu _ xy
    have f := l.inner x y xy yu
    rw [bill.fields _ _ xy yu] at f
    refine weaken s oy ?_ z
    rw [stitch,if_pos xu,stitch,if_pos yu]
    exact f (r.2 _ _ e)
  · refine weaken s oy ?_ z
    rw [held s l cu p.1 w₁,held s l cu p.1 w₂]
    exact r.2 _ _ e
  have xu := (p.2 _ _ e).1
  have f := l.ends _ xu k (weaken s r.1.ord (r.2 _ _ e) (bill.below _ xu))
  have g := weaken s (r.1.toAsc.ordAt (.inl cu)) f z
  rw [stitch,if_pos xu]
  rcases leg with leg|⟨j,h,a,v⟩
  · rw [held s l cu p.1 leg]
    exact g
  refine (language s A).chain s oy g (weaken s oy ?_ v)
  rw [held s l cu p.1 a]
  exact r.2 _ _ h

#print axioms paid
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
