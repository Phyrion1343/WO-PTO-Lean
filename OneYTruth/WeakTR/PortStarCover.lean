import OneYTruth.WeakTR.PortKeepSimple

/-! Sealing replaces each star segment by a single private reference without changing its endpoints. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


def HideStar (t x y : Obj A) :=
  (x = star A ∧ y = privateName t (zero A)) ∨ (x ≠ star A ∧ x = y)

def CoverPiece (t u v : Obj A) :=
  ∃ a b x y, u = triple a b x ∧ v = triple a b y ∧ HideStar t x y

def CoverStars (t w z : Obj A) :=
  ∀ v, mem v z ↔ ∃ u, mem u w ∧ CoverPiece t u v

theorem coverPiece_low (t₀ : Shown B Γ p) (u₀ : Shown B Γ q) (v₀ : Shown B Γ l) :
    Defined B Γ (fun τ => CoverPiece (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair (h3.comp (m4.ground B))))))
      (Defined.and (Defined.arithmetic s ((v₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair h4))))
      (Defined.or (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).eq (Expr.const _ (star A))))
          (Defined.arithmetic s (h4.eq ((Expr.const _ (tag₁ A)).pair ((t₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).pair (Expr.const _ (zero A)))))))
        (Defined.and ((Defined.arithmetic s ((h3.comp (m4.ground B)).eq (Expr.const _ (star A))))).neg
          (Defined.arithmetic s ((h3.comp (m4.ground B)).eq h4)))))))


theorem coverStars_low (t₀ : Shown B Γ p) (w₀ : Shown B Γ q) (z₀ : Shown B Γ l) :
    Defined B Γ (fun τ => CoverStars (p τ) (q τ) (l τ)) := by
  refine allObj s ?_
  intro Y Δ π m v a
  refine (Defined.arithmetic s (a.mem (z₀.comp (m.ground B)))).iff (exObj s ?_)
  intro Z Θ ρ n u c
  exact (Defined.arithmetic s (c.mem (w₀.comp ((m.trans n).ground B)))).and
    (coverPiece_low s (t₀.comp ((m.trans n).ground B)) c (a.comp (n.ground B)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem HideStar.single (p : HideStar t x y) (q : HideStar t x z) : y = z := by
  rcases p with ⟨rfl,rfl⟩|⟨ne,rfl⟩
  · exact (q.resolve_right (fun h => h.1 rfl)).2.symm
  exact (q.resolve_left (fun h => ne h.1)).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CoverStars.unique (p : CoverStars t w y) (q : CoverStars t w z) : y = z :=
  SetTree.ext (fun x => (p x).trans (q x).symm)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CoverStars.part (p : CoverStars t w z) :
    Part z i a b y ↔ ∃ x, Part w i a b x ∧ HideStar t x y := by
  constructor
  · rintro ⟨v,k⟩
    obtain ⟨_,u,_,_,_,_,rfl,h,m⟩ := (p _).mp v
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj h
    exact ⟨_,⟨u,k⟩,m⟩
  rintro ⟨_,⟨u,k⟩,m⟩
  exact ⟨(p _).mpr ⟨_,u,_,_,_,_,rfl,rfl,m⟩,k⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CoverStars.word (p : CoverStars t w z) (q : Word a b w) (k : IsFinite z) :
    Word a b z := by
  refine ⟨q.finish,q.order,k,?_,?_,?_⟩
  · intro x l
    obtain ⟨_,u,_,_,_,_,rfl,rfl,_⟩ := (p _).mp l
    exact ⟨_,_,_,rfl,q.limits u⟩
  · intro i h
    obtain ⟨_,_,x,l⟩ := q.reads _ h
    by_cases e : x = star A
    · exact ⟨_,_,_,p.part.mpr ⟨_,l,.inl ⟨e,rfl⟩⟩⟩
    exact ⟨_,_,_,p.part.mpr ⟨_,l,.inr ⟨e,rfl⟩⟩⟩
  intro i a b x u v y h j
  obtain ⟨_,c,d⟩ := p.part.mp h
  obtain ⟨_,e,f⟩ := p.part.mp j
  obtain ⟨rfl,rfl,rfl⟩ := q.single _ _ _ _ _ _ _ c e
  exact ⟨rfl,rfl,d.single f⟩

theorem cover_stars (q : Word a b w) (t : Obj A) :
    ∃ z, Word a b z ∧ CoverStars t w z := by
  have low : WRel (CoverPiece t) := fun a b => coverPiece_low s (.const _ _) a b
  have k : Single (CoverPiece t) := by
    rintro i y z ⟨_,_,_,_,rfl,rfl,c⟩ ⟨_,_,_,_,h,rfl,d⟩
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj h
    rw [c.single d]
  obtain ⟨_,n,r⟩ := SmallSet.finite_image s (J:=CoverPiece t) low
    (fun _ _ _ p q => k p q) q.finite
  exact ⟨_,CoverStars.word r q n,r⟩

#print axioms cover_stars

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
