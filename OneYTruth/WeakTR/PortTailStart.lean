import OneYTruth.WeakTR.PortCutProjection

/-! Both actual kinds of issuance in §2.3 give a full independent suffix at the physical bottom parent. -/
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


def Appended (p f l u v y z : Obj A) :=
  ∃ e q w t, y = Diagram e q w t ∧ Le u e ∧ Preserved p f l u q w t ∧
    EndsIn u v e q w t z

omit [Nonempty N] [Nonempty R] in
theorem Detached.appended (q : Detached p₀ f l₀ u y z)
    (frm : Frame d p₀ f l₀) (root : lookup p₀ u v) (n : Framed z) :
    Appended p₀ f l₀ u v y z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,c,b,e,t,w⟩ := q
  have a := offset_suffix s c
  have l := Framed.unpack.mp n
  refine ⟨_,_,_,_,rfl,c.start,b,_,_,_,_,_,rfl,l,⟨a.low,a.single,fun r => a.into r,
    a.total,fun r s => a.lt r s,?_,?_,fun g x y => w _ _ _ _ g x y⟩,a⟩
  · intro i j z h
    rw [Encodes.eq e]
    constructor
    · rintro (⟨m,_⟩|⟨k,r,g⟩)
      · exact (a.lower h m).elim
      obtain rfl := a.injective l.tree.ord h r
      rcases g with ⟨p,q⟩|t
      · exact .inl ⟨p,frm.tree.single q root⟩
      exact .inr t
    rintro (⟨r,rfl⟩|r)
    · exact .inr ⟨_,h,.inl ⟨r,root⟩⟩
    exact .inr ⟨_,h,.inr r⟩
  intro i j z h u
  exact (Exact.get t).mpr ⟨(a.into h).2,.inr ⟨_,h,u⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Independent.appended (q : Independent p₀ f l₀ u y z)
    (frm : Frame d p₀ f l₀) (root : lookup p₀ u v) (n : Framed z)
    (w₀ : Framed y) (rooted : ∀ a p f l, z = Diagram a p f l → Rooted (lookup p) a) :
    Appended p₀ f l₀ u v y z := by
  obtain ⟨e,p,w,t,b,q,f',l,D,rfl,rfl,r,a,h,g,y⟩ := q.state
  have l₁ := Framed.unpack.mp n
  have z₁ := Framed.unpack.mp w₀
  have ord := member_ord frm.tree.ord (frm.edges.get.mp root).1
  have le : Le u e := by
    rcases SetTree.Build.compare _ _ ord z₁.tree.ord with m|m|m
    · exact .inl m
    · exact .inr m
    obtain ⟨_,h⟩ := frm.word (frm.tree.ord.1 _ (frm.edges.get.mp root).1 _ m)
    exact (SetTree.irrefl _ (z₁.full.domain ((r.word m).mpr h))).elim
  refine ⟨_,_,_,_,rfl,le,r,_,_,_,_,D,rfl,l₁,⟨a.low,a.single,fun h => a.into h,a.total,
    fun p q => a.lt p q,?_,fun p q => (g _ _ _ p).mp q,fun a b c => y _ _ _ _ a b c⟩,a⟩
  intro i j z t
  by_cases u : i = zero A
  · subst i
    have nr := l₁.tree.empty (a.into t).1
    rw [h.1 j z t]
    constructor
    · exact fun b => .inl ⟨nr,frm.tree.single b root⟩
    rintro (⟨_,rfl⟩|⟨_,v,_⟩)
    · exact root
    exact (nr _ v).elim
  rw [h.2 _ _ _ t u]
  obtain ⟨_,v⟩ := rooted _ _ _ _ rfl i (a.into t).1 u
  exact (or_iff_right (fun p => p.1 _ v)).symm

#print axioms Independent.appended
#print axioms Detached.appended

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
