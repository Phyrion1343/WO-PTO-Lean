import OneYTruth.WeakTR.PortSumScale

/-! A strictly increasing map of cuts induces a total reading map in the opposite direction. The least upper cut also handles limit positions. -/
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

structure Embeds (D : Class₂ A) (d e : Obj A) : Prop where
  single : Single D
  finish : IsOrd e
  start : D (zero A) (zero A)
  stop : D d e
  full : ∀ i, Le i d → ∃ j, D i j ∧ Le j e
  lt : ∀ ⦃a b a' b'⦄, Le b d → D a a' → D b b' → mem a b → mem a' b'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Embeds.bound (p : Embeds D d e) (v : Le i d) (h : D i j) : Le j e := by
  obtain ⟨_,u,z⟩ := p.full _ v
  rwa [p.single u h] at z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Embeds.le (p : Embeds D d e) (z : Le b d) (u : D a a') (v : D b b')
    (l : Le a b) : Le a' b' :=
  l.elim (fun l => .inl (p.lt z u v l)) (fun r => .inr (p.single (r ▸ u) v))

theorem Embeds.cutsMap (p : Embeds D d e) (w : WRel D) (o : IsOrd d) : CutsMap D d e := by
  refine ⟨p.single,p.finish,p.start,p.stop,p.full,@p.lt,?_⟩
  intro j l
  let P (i : Obj A) := ∃ y, D i y ∧ Le j y
  have u : Wide P := by
    intro X Γ i h
    refine exObj s ?_
    intro Y Δ π m y z
    exact (w (h.comp (m.ground B)) z).and (le_def s (.const _ j) z)
  obtain ⟨i,h,⟨v,r,t⟩,n⟩ := Wide.minimal s (P:=P) u ⟨d,o,e,p.stop,l.2⟩
  have i₀ : mem (zero A) i := by
    rcases at_zero h with rfl|q
    · obtain rfl := p.single p.start r
      exact (opposite (zero_ord _) t l.1).elim
    exact q
  have z : Le i d := by
    rcases SetTree.Build.compare _ _ h o with g|g|g
    · exact .inl g
    · exact .inr g
    exact (n _ g ⟨_,p.stop,l.2⟩).elim
  refine ⟨_,⟨i₀,z⟩,?_⟩
  intro a a' b k
  have y := (p.bound b k).ord p.finish
  have x := Le.ord l.2 p.finish
  rcases SetTree.Build.compare _ _ (b.ord o) h with g|g|g
  · have m : mem a' j := by
      rcases SetTree.Build.compare _ _ y x with h|h|h
      · exact h
      · exact (n _ g ⟨_,k,.inr h.symm⟩).elim
      exact (n _ g ⟨_,k,.inl h⟩).elim
    exact ⟨iff_of_true g m,iff_of_false (fun b₀ => opposite (b.ord o) b₀ g)
      (fun b => opposite y b m)⟩
  · subst a
    obtain rfl := p.single k r
    exact ⟨iff_of_false (SetTree.irrefl _) (opposite y t),iff_of_true (.inr rfl) t⟩
  have f := t.chain (p.le b r k (.inl g)) y
  exact ⟨iff_of_false (opposite (b.ord o) (.inl g)) (opposite y f),iff_of_true (.inl g) f⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem unchanged (o : IsOrd d) : CutsMap Eq d d := by
  refine ⟨fun _ _ _ p q => p.symm.trans q,o,rfl,rfl,fun i l => ⟨i,rfl,l⟩,?_,?_⟩
  · rintro a b _ _ _ rfl rfl g
    exact g
  intro j l
  refine ⟨_,l,?_⟩
  rintro _ _ _ rfl
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms Embeds.cutsMap
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
