import OneYTruth.WeakTR.RowLabels

/-! For an unraised copy, use all prices on the left, use the old labels on the right and send the cheap terminal edges to the cut. -/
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

namespace Rows

def Comes (T : Obj A → Obj A → Obj A → Prop) (P₀ : Obj A → Obj A)
    (c u k i x y : Obj A) :=
  (mem y u ∧ T i x y) ∨
  (y = u ∧ mem i k ∧ T i x u) ∨
  (∃ h l, T i h l ∧ Retains c u P₀ x h ∧ Retains c u P₀ y l)

theorem advance (n : N) (u₀ : u = num A (A.raw.S n)) (p : DiagramAt u T)
    (q : DiagramAt v₀ I) (pay : T k c u) (m : Shift c u v₀ P₀)
    (b : ∀ i x y, I i x y → Comes T P₀ c u k i x y)
    (r : Cost s T u w) : Cost s I v₀ w := by
  obtain ⟨F,a,rfl⟩ := restore s p r
  have cu := (p.2 _ _ _ pay).2.1
  obtain ⟨C,f,d,t⟩ := diagonal (A:=A) s (A.raw.S n)
  rw [← u₀] at t
  obtain ⟨G,l⟩ := reflect_many s n u₀ cu a.1 f d (a.2 _ _ _ pay)
  have h := l.joined s a.1 m p.1
  rw [← m.endAt (F:=F) (G:=G)]
  refine save s q ⟨h,?_⟩
  intro i x y e
  rcases b _ _ _ e with ⟨yu,v⟩|⟨rfl,ik,v⟩|⟨j,z,v,a₁,a₂⟩
  · obtain ⟨iu,xy,_⟩ := p.2 _ _ _ v
    rw [stitch,if_pos (show mem x u from p.1.1 _ yu _ xy),stitch,if_pos yu]
    have j := l.inner _ _ _ iu xy yu
    rw [t i iu] at j
    exact j (a.2 _ _ _ v)
  · obtain ⟨iu,xu,_⟩ := p.2 _ _ _ v
    have j := l.ends _ _ iu xu
    rw [t i iu] at j
    rw [stitch,if_pos xu,stitch,if_neg (SetTree.irrefl _),m.cut]
    exact j ik (a.2 _ _ _ v)
  rw [l.held s cu p.1 a₁,l.held s cu p.1 a₂]
  exact a.2 _ _ _ v

theorem trim (p : DiagramAt u T) (q : DiagramAt v₀ I)
    (r : mem v₀ u) (t : ∀ i x y, I i x y → T i x y)
    (b : Cost s T u w) : ∃ z, Cost s I v₀ z ∧ mem z w := by
  obtain ⟨F,a,rfl⟩ := restore s p b
  have g : Above F v₀ (omega A) := by
    refine ⟨⟨a.1.defn,a.1.toAsc.ordAt (.inl r),?_⟩,?_⟩
    · exact fun x y m k => a.1.inc _ _ m (Through.trans k (.inl r) p.1)
    exact fun _ k => a.1.high _ (k.trans (.inl r) p.1)
  exact ⟨_,save s q ⟨g,fun i x y h => a.2 _ _ _ (t _ _ _ h)⟩,a.1.inc _ _ r (.inr rfl)⟩

#print axioms advance
#print axioms trim

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
