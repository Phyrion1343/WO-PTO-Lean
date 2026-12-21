import OneYTruth.WeakTR.PortCutEmbedding

/-! Translate the original positions [c,l] in order above c+s. Below c every cut is fixed. -/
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

def Raise (c g t x y : Obj A) :=
  (mem x c ∧ x = y) ∨ (∃ i, lookup g x i ∧ lookup t (pair (tag₁ A) i) y)

theorem raise_low (c g t : Obj A) : WRel (Raise c g t) := by
  intro X Γ x y h v
  refine (Defined.arithmetic s ((h.mem (.const _ c)).and (h.eq v))).or (exObj s ?_)
  intro Y Δ π m i z
  let l := m.ground B
  exact Defined.arithmetic s (((Expr.const _ g).entry (h.comp l) z).and
    ((Expr.const _ t).entry ((Expr.const _ (tag₁ A)).pair z) (v.comp l)))

structure Heating (c d u g t a b w : Obj A) : Prop where
  pivot : InPort c d
  ord : IsOrd d
  add : Le c u
  source : ∀ x, mem x a ↔ Le c x ∧ Le x d
  index : Positions a mem g b
  order : Ordered a mem
  scale : SumScale u b t w

variable {x' y' : Obj A}
variable (h₀ : Heating c d u g t a b w)
include h₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.full (l : Le c x) (r : Le x d) :
    ∃ i y, lookup g x i ∧ lookup t (pair (tag₁ A) i) y := by
  obtain ⟨i,q,z⟩ := h₀.index.at_point ((h₀.source x).mpr ⟨l,r⟩)
  obtain ⟨y,h⟩ := h₀.scale.total _ z
  exact ⟨i,y,q,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.gap (h : mem x c) (p : lookup g x i) : False :=
  let l := ((h₀.source _).mp (h₀.index.domain.domain p)).1
  SetTree.irrefl _ (l.up (Le.ord h₀.pivot.2 h₀.ord) h)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.single : Single (Raise c g t) := by
  rintro x y z (⟨m,rfl⟩|⟨i,p,h⟩) (⟨n,rfl⟩|⟨j,q,l⟩)
  · rfl
  · exact (h₀.gap m q).elim
  · exact (h₀.gap n p).elim
  obtain rfl := h₀.index.domain.single p q
  exact h₀.scale.single h l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.lt (p : Raise c g t x x') (q : Raise c g t y y') (l : mem x y) :
    mem x' y' := by
  rcases q with ⟨m,rfl⟩|⟨j,v,r⟩
  · exact h₀.single (.inl ⟨(Le.ord h₀.pivot.2 h₀.ord).1 _ m _ l,rfl⟩) p ▸ l
  rcases p with ⟨m,rfl⟩|⟨i,k,e⟩
  · obtain ⟨_,f,h⟩ := h₀.scale.bound r
    have o := member_ord h₀.scale.ord h
    exact f.down o (h₀.add.down (f.ord o) m)
  exact (h₀.scale.less e r).mpr ((h₀.index.lt h₀.order k v).mpr l)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.first : Raise c g t c u := by
  obtain ⟨i,_,p,k⟩ := h₀.full (.inr rfl) h₀.pivot.2
  have q := (h₀.scale.bound k).1
  have l : zero A = i := by
    rcases at_zero (member_ord (h₀.index.ordinal h₀.order) q) with l|l
    · exact l
    obtain ⟨x,_,j,r⟩ := (h₀.index.predecessors _ _ p _).mp l
    exact (h₀.gap j r).elim
  subst i
  exact .inr ⟨_,p,h₀.scale.first q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Heating.embeds (m : Raise c g t d e) : Embeds (Raise c g t) d e := by
  obtain ⟨i,y,v,r⟩ := h₀.full h₀.pivot.2 (.inr rfl)
  obtain rfl := h₀.single (.inr ⟨_,v,r⟩) m
  refine ⟨h₀.single,member_ord h₀.scale.ord (h₀.scale.bound r).2.2,
    .inl ⟨h₀.pivot.1,rfl⟩,m,?_,fun _ _ _ _ _ => h₀.lt⟩
  intro x l
  have a : ∃ y, Raise c g t x y := by
    rcases SetTree.Build.compare _ _ (l.ord h₀.ord) (Le.ord h₀.pivot.2 h₀.ord) with h|h
    · exact ⟨_,.inl ⟨h,rfl⟩⟩
    obtain ⟨_,_,v,r⟩ := h₀.full (h.symm.imp id Eq.symm) l
    exact ⟨_,.inr ⟨_,v,r⟩⟩
  obtain ⟨_,q⟩ := a
  exact ⟨_,q,l.elim (fun p => .inl (h₀.lt q m p)) (fun p => .inr (h₀.single (p ▸ q) m))⟩

#print axioms Heating.embeds
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
