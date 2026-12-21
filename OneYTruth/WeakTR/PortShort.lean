import OneYTruth.WeakTR.PortAdvance

/-! Restriction of an address map at a pair of corresponding final columns. -/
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


def Short (D : Class₂ A) (i j v : Obj A) := mem j i ∧ D j v

omit [Nonempty N] [Nonempty R] in
theorem short_low (k : WRel D) (i : Obj A) : WRel (Short D i) :=
  fun x y => (Defined.arithmetic s (x.mem (.const _ i))).and (k x y)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Short.single (k : Single D) (i : Obj A) : Single (Short D i) :=
  fun _ _ _ p q => k p.2 q.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.shrink (q : Transport Eq D w z)
    (l : ∀ b c j, mem (triple b c (Addr j)) w → mem j i) :
    Transport Eq (Short D i) w z := by
  intro y
  rw [q]
  constructor
  · rintro ⟨_,u,_,_,_,_,_,_,rfl,rfl,rfl,rfl,h⟩
    refine ⟨_,u,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    rcases h with ⟨_,_,rfl,rfl,p⟩|p
    · exact .inl ⟨_,_,rfl,rfl,l _ _ _ u,p⟩
    exact .inr p
  rintro ⟨_,u,_,_,_,_,_,_,rfl,rfl,rfl,rfl,h⟩
  refine ⟨_,u,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  rcases h with ⟨_,_,rfl,rfl,_,p⟩|p
  · exact .inl ⟨_,_,rfl,rfl,p⟩
  exact .inr p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.shrink (p : Frame d p₀ f l₀) (n : mem i d)
    (k : mem j i) (t : lookup f j w) (h : Transport Eq D w z) :
    Transport Eq (Short D i) w z := by
  obtain ⟨_,_,u⟩ := p.words.2 _ _ t
  refine Transport.shrink h ?_
  intro b c x m
  have g : Link f c j x := ⟨_,t,_,_,m,(u.limits m).2.1,.inr rfl⟩
  exact (member_ord p.tree.ord n).1 _ k _ (p.prior _ _ _ g).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.before (h : Exact (lookup p₀) i p₁) : SameBefore i p₀ p₁ :=
  fun _ _ t => ⟨fun p => h.get.mpr ⟨t,p⟩,fun q => (h.get.mp q).2⟩

variable (sp : Spine D d p₀ e p₁) (last : D i v)
    (vis : Preorder (lookup p₀) d) (pv : Exact (lookup p₀) i p₂)
    (pw : Exact (lookup p₁) v p₃)
include sp last vis pv pw

omit [Nonempty N] [Nonempty R] in
theorem Spine.shorter : Spine (Short D i) i p₂ v p₃ := by
  have m := member_ord vis.ord (sp.ends last).1
  refine ⟨short_low s sp.low i,Short.single sp.single _,fun a =>
    ⟨a.1,(sp.lt a.2 last).mp a.1⟩,?_,fun a b => sp.lt a.2 b.2,?_⟩
  · intro j k
    obtain ⟨z,l⟩ := sp.all j (vis.ord.1 _ (sp.ends last).1 _ k)
    exact ⟨z,k,l⟩
  rintro j z w ⟨n,r⟩
  rw [← pw.before _ _ ((sp.lt r last).mp n),sp.parent r]
  constructor
  · rintro ⟨y,p,h⟩
    have b := m.1 _ n _ (vis.back (sp.ends r).1 p)
    exact ⟨y,(pv.before _ _ n).mp p,b,h⟩
  rintro ⟨y,p,_,h⟩
  exact ⟨y,(pv.get.mp p).2,h⟩

#print axioms Spine.shorter

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
