import OneYTruth.WeakTR.StaticDef

/-! Decrease the final label exactly once after any internally finite number of charged copies. -/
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

def Insert (D₀ e f u v₀ : Obj A) :=
  ∃ (n : N) (J K : Class₂ A) (C R₀ P₀ P₁ : Obj A → Obj A) (c : Obj A),
    u = num A (A.raw.S n) ∧ Quotes e J C ∧ Quotes f K R₀ ∧
    Shape u J ∧ Shape v₀ K ∧ J c u ∧ Shift c u v₀ P₀ ∧ Bill C P₁ u ∧
    (∀ t, mem (P₁ t) D₀) ∧ ∀ x y, K x y → Recover J C P₀ P₁ c u x y (R₀ (pair x y))

def Shorter (e f u v₀ : Obj A) :=
  ∃ (J K : Class₂ A) (C R₀ : Obj A → Obj A), Quotes e J C ∧ Quotes f K R₀ ∧
    Shape u J ∧ Shape v₀ K ∧ mem v₀ u ∧
    ∀ x y, K x y → J x y ∧ Through (R₀ (pair x y)) (C (pair x y))

theorem Insert.pass (m : Insert D₀ e f u v₀) (p : ValueAt s D₀ e u w) :
    ValueAt s D₀ f v₀ w := by
  obtain ⟨n,J,K,C,R₀,P₀,P₁,c,l,t,g,a,b,k,q,h,y,z⟩ := m
  obtain ⟨F,d,rfl⟩ := restore s t a p
  obtain ⟨G,r,v⟩ := paid s n l d a b k q h y z
  rw [← v]
  exact save s g b r

theorem Shorter.decrease (m : Shorter e f u v₀) (p : ValueAt s D₀ e u w) :
    ∃ y, ValueAt s D₀ f v₀ y ∧ mem y w := by
  obtain ⟨J,K,C,R₀,h,l,b,d,r,t⟩ := m
  obtain ⟨F,a,rfl⟩ := restore s h b p
  have g : Above F v₀ D₀ := by
    refine ⟨⟨a.1.defn,a.1.toAsc.ordAt (.inl r),?_⟩,?_⟩
    · exact fun x y m k => a.1.inc _ _ m (Through.trans k (.inl r) b.1)
    exact fun _ k => a.1.high _ (k.trans (.inl r) b.1)
  refine ⟨_,save s l d ⟨g,?_⟩,a.1.inc _ _ r (.inr rfl)⟩
  intro x y m
  obtain ⟨e,k⟩ := t _ _ m
  exact weaken s (g.toAsc.ordAt (d.2 _ _ m).2) (a.2 _ _ e) k

#print axioms Insert.pass
#print axioms Shorter.decrease
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
