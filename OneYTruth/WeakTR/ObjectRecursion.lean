import OneYTruth.WeakTR.ClassOperator

/-! Weak class recursion along each given ordinal. Each section sees only the strict prefix, regardless of the order code used. -/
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

def Satisfies (F : Clause A) (a : Obj A) (J : Class₂ A) :=
  ∀ i, mem i a → ∀ x, J i x ↔ F (prior J i) i x

variable {F : Clause A}

theorem recursion (d : LowClause F) (o : SetTree.Build.Ord a) :
    ∃ J, WRel J ∧ Satisfies F a J := by
  obtain ⟨L⟩ := listing s o
  obtain ⟨E,h⟩ := Defined.solve (p:=L.action F) (L.low s (F:=F) d) s L.wo
  refine ⟨L.read E,L.wide s E,?_⟩
  intro i l x
  constructor
  · rintro ⟨j,t,rfl,Z,k,m⟩
    obtain ⟨H,v,w⟩ := h j
    obtain ⟨_,y,b,r⟩ := (w _).mp m
    obtain rfl := same rfl b k
    rwa [L.earlier v] at r
  intro r
  obtain ⟨j,t,rfl⟩ := (L.onto _).mp l
  obtain ⟨Z,k⟩ := give s x
  obtain ⟨H,v,w⟩ := h j
  exact ⟨j,t,rfl,Z,k,(w _).mpr ⟨t,x,k,by rwa [L.earlier v]⟩⟩

theorem agreement (p : WRel J) (q : WRel K)
    (o : SetTree.Build.Ord a) (u : Satisfies F a J) (v : Satisfies F b K)
    (l : ∀ i, mem i a → mem i b) :
    ∀ i, mem i a → ∀ x, J i x ↔ K i x := by
  let P (i : Obj A) := mem i a → ∀ x, J i x ↔ K i x
  have d : Wide P := by
    intro X Γ i h
    refine (Defined.arithmetic s (h.mem (.const _ _))).imp (allObj s ?_)
    intro Y Δ π m x t
    exact (p (h.comp (m.ground B)) t).iff (q (h.comp (m.ground B)) t)
  refine Wide.induct s (P:=P) d ?_
  intro i r c x
  have e : prior J i = prior K i := by
    funext j y
    exact propext (and_congr_right fun t => r j t (o.1 _ c _ t) y)
  rw [u i c,v i (l i c),e]

theorem extend (d : LowClause F) (p : WRel J) (o : SetTree.Build.Ord a)
    (u : Satisfies F a J) (r : SetTree.Build.Ord b) (l : ∀ i, mem i a → mem i b) :
    ∃ K, WRel K ∧ Satisfies F b K ∧ ∀ i, mem i a → ∀ x, J i x ↔ K i x := by
  obtain ⟨K,q,v⟩ := recursion s (F:=F) d r
  exact ⟨K,q,v,agreement s (J:=J) (K:=K) p q o u v l⟩

#print axioms recursion
#print axioms extend
end Countable
end Inner

end OneY.WeakTR.Source
