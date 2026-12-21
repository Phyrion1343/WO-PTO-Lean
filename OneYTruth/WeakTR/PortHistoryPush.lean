import OneYTruth.WeakTR.PortHistoryKB

/-! Issuing a forest opens its singleton history. Each subsequent internal step appends the exact new state and strictly decreases its KB position. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem begin_history (l : mem x d) (k : ¬Bad J x) :
    ∃ f, Legal J d f ∧ Final f (zero A) x := by
  obtain ⟨f,h⟩ := SetTree.adjoin (zero A) (pair (zero A) x)
  have single (i y) : lookup f i y ↔ i = zero A ∧ y = x := by
    rw [lookup,SetTree.adjoin_entry h]
    exact or_iff_right fun p => SetTree.zero _ _ (SetTree.entry_iff.mp p)
  have v := (single _ _).mpr ⟨rfl,rfl⟩
  have u (z) : mem z (num A (A.raw.S A.raw.zero)) ↔ z = zero A :=
    (SetTree.successor _ _ _).trans (or_iff_right (SetTree.zero _ _))
  refine ⟨f,⟨⟨_,(SetTree.finite _).mpr (full A (A.raw.S A.raw.zero)),
    ⟨?_,?_⟩,?_⟩,?_,x,v,k⟩,v,?_⟩
  · intro z b
    rcases (h z).mp b with p|rfl
    · exact (SetTree.zero _ _ p).elim
    exact ⟨_,_,(u _).mpr rfl,SetTree.pair_iff.mpr rfl⟩
  · intro j b
    obtain rfl := (u _).mp b
    exact ⟨x,v,fun y e => ((single _ _).mp e).2⟩
  · intro i y e
    exact ((single _ _).mp e).2.symm ▸ l
  · intro i j x y p _ e
    exact (SetTree.zero _ _ (((single _ _).mp e).1 ▸ p.1)).elim
  rintro i ⟨y,p⟩
  exact .inr ((single _ _).mp p).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem push_history (t : Legal J d f) (p : Final f i x) (k : J x y) (r : mem y d) :
    ∃ g j, Legal J d g ∧ Final g j y ∧ Later i j ∧
      SetTree.Adjoin f (pair j y) g ∧ Ahead K g f := by
  have a := t.1
  obtain ⟨n,m,l,_⟩ := a
  have b : Later i n := ⟨l.domain p.1,fun j h =>
    p.2 _ (by obtain ⟨y,u,_⟩ := l.2 j h; exact ⟨y,u⟩)⟩
  obtain ⟨g,v,j,_,h,_,e⟩ := SetTree.append t.1 r
  have eq : j = n := by
    apply SetTree.ext
    intro z
    constructor
    · intro a
      obtain ⟨y,u,_⟩ := h.2 _ a
      exact l.domain u
    intro a
    obtain ⟨y,u,_⟩ := l.2 _ a
    exact h.domain u
  subst j
  have h' : SetTree.Adjoin f (pair n y) g := fun z =>
    (e z).trans (or_congr Iff.rfl SetTree.pair_iff)
  have entry (z u) := SetTree.adjoin_entry h' z u
  have inc : Prefix f g := fun _ _ t => (entry _ _).mpr (.inl t)
  obtain ⟨z,c,u⟩ := t.2.2
  refine ⟨g,n,⟨v,?_,z,inc _ _ c,u⟩,⟨(entry _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩,
    b,h',n,y,?_,(entry _ _).mpr (.inr ⟨rfl,rfl⟩),fun _ a => (SetTree.irrefl _ (l.domain a)).elim⟩
  · intro j m x' y' q a w
    rcases (entry _ _).mp w with e|⟨rfl,rfl⟩
    · obtain ⟨p',r⟩ := t.1.get e q.1
      exact t.2.1 _ _ _ _ q (Word.unique v (inc _ _ r) a ▸ r) e
    have m' : j = i := before_eq q b
    subst j
    exact Word.unique v (inc _ _ p.1) a ▸ k
  · rintro j ⟨x,a⟩
    exact ((entry _ _).mp a).imp (fun e => l.domain e) And.left
  intro j h y e
  exact ((entry _ _).mp e).resolve_right fun p => SetTree.irrefl _ (p.1 ▸ h)

#print axioms begin_history
#print axioms push_history
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
