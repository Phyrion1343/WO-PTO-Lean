import OneYTruth.WeakTR.BackProjection

/-! The internal frame operation is an instance of the simultaneous row advance. -/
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

open Script.Internal
variable (H₀ : ModelOf numberTruth B.test B.sets)
variable {n₁ n₂ n₃ n₄ : X → N} {m : ℕ}
set_option maxHeartbeats 1400000

omit s [Nonempty R] [Nonempty O] in
theorem retains_num (d u x z : N)
    (p : ∀ i, P₀ (num A i) = num A (project H₀ A d u i)) (t : kept H₀ A d u x z) :
    Retains (num A (A.raw.S d)) (num A (A.raw.S u)) P₀
      (num A (A.raw.S x)) (num A (A.raw.S z)) := by
  rcases t with ⟨l,rfl⟩|⟨l,e⟩
  · exact .inl ⟨(SetTree.lt_num _ _ _).mpr ((lift_lt H₀ A _ _).mpr l),rfl⟩
  refine .inr ⟨fun h => l ((lift_lt H₀ A _ _).mp ((SetTree.lt_num _ _ _).mp h)),?_⟩
  rw [p,e]

theorem due_step (m : ℕ) (i l k c n : N) (v : (widthNo H₀ m).app i = A.raw.S l)
    (e : Pays A m i A.raw.zero k c) (r : Due s H₀ m i n w) :
    Due s H₀ m i (A.raw.S n) w := by
  let u := (stopNo H₀ m).eval A i n
  let d := (gateNo H₀ m).eval A i n
  obtain ⟨a,t,o,b⟩ := frame_paid H₀ A m i l k c n v e
  obtain ⟨P,h,g⟩ := projected s H₀ A d u
  have sh := projection H₀ d u _ o b h g
  have eq : B.test lessIndex u (A.raw.S u) :=
    (SetTree.lt_num _ _ _).mp ((SetTree.successor A u _).mpr (.inr rfl))
  have pay : virtual A H₀ m i n (num A k) (num A (A.raw.S d)) (num A (A.raw.S u)) :=
    ⟨k,d,u,rfl,rfl,rfl,eq,t⟩
  refine advance s u rfl (virtual_shape H₀ m i l k c n v e)
    (virtual_shape H₀ m i l k c (A.raw.S n) v e) pay sh ?_ r
  rintro _ _ _ ⟨j,x,y,rfl,rfl,rfl,yv,f⟩
  rcases frame_recover H₀ A m i l k c n j y x v e yv f with
    ⟨l',p⟩|⟨rfl,j',p⟩|⟨z,t,l',p,g₁,g₂⟩
  · exact .inl ⟨(SetTree.lt_num _ _ _).mpr ((lift_lt H₀ A _ _).mpr l'),
      j,x,y,rfl,rfl,rfl,A.linear.trans _ _ _ l' eq,p⟩
  · exact .inr (.inl ⟨rfl,(SetTree.lt_num _ _ _).mpr j',j,x,u,rfl,rfl,rfl,eq,p⟩)
  exact .inr (.inr ⟨_,_,⟨j,z,t,rfl,rfl,rfl,l',p⟩,
    retains_num H₀ d u x z g g₁,retains_num H₀ d u y t g g₂⟩)

#print axioms due_step

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
