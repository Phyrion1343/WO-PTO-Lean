import OneYTruth.WeakTR.PortDeltaFrame

/-! Realization of [0] and δ, including the case of a missing bottom parent. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
include frm last₀

theorem Frame.before :
    ∃ a b, Exact (lookup p₀) u a ∧ Exact (lookup f) u b := by
  have o := member_ord frm.tree.ord last₀
  have n := (omega_ord _).1 _ frm.size _ last₀
  let K := fun i j => mem i u ∧ lookup p₀ i j
  have v : WRel K := fun i j => Defined.arithmetic s
    ((i.mem (.const _ u)).and ((Expr.const _ p₀).entry i j))
  obtain ⟨e,r⟩ := rows s u u
  let P (z : Obj A) := ∃ i j, z = pair i j ∧ K i j
  have w : Wide P := by
    intro X Γ z q
    refine exObj s ?_
    intro Y Δ π m i l
    refine exObj s ?_
    intro Z Θ ρ t j h
    let k := l.comp (t.ground B)
    exact (Defined.arithmetic s ((q.comp ((m.trans t).ground B)).eq (k.pair h))).and (v k h)
  obtain ⟨a,c⟩ := Wide.separate s (P:=P) w e
  have y : WRel (lookup f) :=
    fun i j => Defined.arithmetic s ((Expr.const _ f).entry i j)
  obtain ⟨_,_,g⟩ := graph s (D:=lookup f) y (finite_num s n) (frm.full.restrict frm.tree.ord last₀)
  refine ⟨a,_,?_,g⟩
  intro z
  rw [c]
  refine ⟨And.right,fun k => ⟨(r _).mpr ?_,k⟩⟩
  obtain ⟨_,_,rfl,l,q⟩ := k
  exact ⟨_,_,rfl,l,o.1 _ l _ (frm.tree.back (frm.tree.ord.1 _ last₀ _ l) q)⟩

theorem Frame.erase : ∃ z, Erase p₀ f l₀ u z ∧ Framed z := by
  obtain ⟨_,_,a,b⟩ := frm.before s last₀
  have y : WRel (lookup l₀) :=
    fun i j => Defined.arithmetic s ((Expr.const _ l₀).entry i j)
  obtain ⟨l,_,k⟩ := graph s (D:=lookup l₀) y
    (finite_num s ((omega_ord _).1 _ frm.size _ last₀)) (frm.data.restrict frm.tree.ord last₀)
  exact ⟨_,⟨_,_,_,rfl,a,b,k⟩,Erase.frame s frm last₀ ⟨_,_,_,rfl,a,b,k⟩⟩

theorem Frame.delta (m : Obj A) : ∃ z, Delta p₀ f l₀ u m z ∧ Framed z := by
  obtain ⟨_,_,a,b⟩ := frm.before s last₀
  obtain ⟨_,_,k⟩ := graph s (D:=DeltaAt p₀ l₀ u m) (deltaAt_rel s _ _ _ _)
    (finite_num s ((omega_ord _).1 _ frm.size _ last₀)) (deltaMap frm last₀ m)
  exact ⟨_,⟨_,_,_,rfl,a,b,k⟩,Delta.frame s frm last₀ ⟨_,_,_,rfl,a,b,k⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.no_parent (q : ∀ i, ¬lookup p₀ u i) (p : Delta p₀ f l₀ u m z) :
    Erase p₀ f l₀ u z := by
  obtain ⟨_,_,_,rfl,a,b,c⟩ := p
  refine ⟨_,_,_,rfl,a,b,?_⟩
  intro x
  rw [show mem x _ ↔ _ from c x]
  constructor
  · rintro ⟨_,_,rfl,l,_,_,k,⟨y,_⟩|⟨_,rfl⟩⟩
    · exact (q _ y).elim
    exact ⟨_,_,rfl,l,k⟩
  rintro ⟨_,_,rfl,l,k⟩
  obtain ⟨_,_,t⟩ := frm.mark (frm.tree.ord.1 _ last₀ _ l)
  obtain rfl := frm.data.single k t
  exact ⟨_,_,rfl,l,_,_,t,.inr ⟨q _,rfl⟩⟩

#print axioms Frame.delta
#print axioms Frame.no_parent
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
