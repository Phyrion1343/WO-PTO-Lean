import OneYTruth.WeakTR.PortHotColumn

/-! A chip is heated exactly when its actual owner belongs to the cone. -/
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

variable (frm : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x c)
    (r₀ : AddressMap x u a b g e h)
include frm fire

theorem Warm.height (n : mem i d) (p : Warm f l₀ c x i) (v : SizeAt f i e) : InPort c e := by
  rcases p with q|⟨k,t⟩
  · exact q.height s frm n v
  obtain ⟨_,l,_⟩ := (t.first s (frm.inside c) n (link_low s _ _)).resolve_left
    (fire.root.1.off_chip frm.data.single k)
  obtain ⟨_,p,r⟩ := v
  obtain ⟨_,_,q⟩ := (Link.address frm.words p).mp l
  exact r.span q

theorem Warm.chip_iff (n : mem i d) (p : Belongs (lookup p₀) l₀ i y) :
    Warm f l₀ c x i ↔ Cone f l₀ c x y := by
  obtain ⟨_,v,a,ht,_,w⟩ := frm.chip n p.chip
  obtain rfl := p.unique frm.tree.single frm.data.single a
  have ne := fire.root.1.off_chip frm.data.single p.chip
  constructor
  · rintro (⟨q,_⟩|⟨_,l⟩)
    · exact (q.1.off_chip frm.data.single p.chip rfl).elim
    obtain ⟨_,t,k⟩ := (l.first s (frm.inside c) n (link_low s _ _)).resolve_left ne
    obtain ⟨_,rfl⟩ := (w _ _).mp t
    exact ⟨.inl p.owner,k⟩
  intro q
  have low : Le c v := by
    by_cases yx : y = x
    · subst y
      exact .inr (fire.2.2.1.unique frm.words ht)
    obtain ⟨o,_,m,u⟩ := ht
    have t := (Exists.choose_spec m).1
    have z := Interior.height s frm ⟨q,yx⟩ (frm.full.domain t) m
    exact .inl (Le.up z.2 o u.1)
  exact .inr ⟨p.chip,(Trace.edge ((w _ _).mpr ⟨⟨((fire.payment frm).pos frm.words).1,low⟩,
    rfl⟩)).trans q.2⟩

omit fire in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Warm.no_exit (v : Kind l₀ i (exitT A)) : ¬ Warm f l₀ c x i := by
  rintro (⟨q,_⟩|⟨q,_⟩)
  · exact q.1.off_exit frm.data.single v rfl
  rcases q with q|q <;> exact tag₁₂ A (pair_split (q.unique frm.data.single v)).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Warm.real (n : mem i d) (p : Warm f l₀ c x i) (l : lookup f i w) :
    RealAbove w c := by
  rcases p with q|⟨k,_⟩
  · exact q.real fire.2.2.2 l
  obtain ⟨_,_,_,_,⟨_,h,t⟩,v⟩ := frm.chip n k
  obtain rfl := frm.full.single h l
  rintro j z ⟨_,_,a⟩ _
  have y := (Link.address frm.words h).mp ((v j _).mpr ⟨t.span a,rfl⟩)
  exact ⟨_,t.unique ⟨_,_,a⟩ y⟩

#print axioms Warm.chip_iff
#print axioms Warm.real
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
