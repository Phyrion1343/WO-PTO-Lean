import OneYTruth.WeakTR.PortMirrorAppend

/-! The physical attachment common to full reissues and ordinary template calls. -/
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


variable {l₄ : Obj A}

structure Grafted (D : Class₂ A) (u p f l r q k e p' w l' : Obj A) : Prop where
  frame : Frame e p' w l'
  bound : Le u e
  suffix : Suffix D u r e
  same : Preserved p f l u p' w l'
  parent : ∀ {i v z}, D i v → (lookup p' v z ↔
    (RootAt q i ∧ lookup p u z) ∨ ∃ j, lookup q i j ∧ D j z)
  label : ∀ {i v z}, D i v → lookup k i z → lookup l' v z

omit [Nonempty N] [Nonempty R] in
theorem Grafted.of_scale (a₀ : SumScale u r g e) (o : IsOrd r)
    (frm : Frame e p₂ W₀ l₂)
    (ed : GraftEdges p₀ p₄ u g p₂) (lab : GraftData l₀ l₄ u g e l₂)
    (wd : GraftWords f W₂ u g a h e W₀) :
    Grafted (Offset g) u p₀ f l₀ r p₄ l₄ e p₂ W₀ l₂ :=
  ⟨frm,a₀.start,offset_suffix s a₀,graft_preserved s a₀ ed lab wd,
    fun t => graft_parent s a₀ o ed t,fun t b => (graft_label s a₀ o lab t).mp b⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Grafted.of_full (frm : Frame e p₂ W₀ l₂)
    (same : Preserved p₀ f l₀ u p₂ W₀ l₂)
    (sf : Suffix D u r e) (att : Attached D (lookup p₀) (lookup p₂) (lookup p₄) u)
    (lab : ∀ i v z, D i v → (lookup l₄ i z ↔ lookup l₂ v z))
    (tree : Preorder (lookup p₄) r) (root : Rooted (lookup p₄) r)
    (pos : mem (zero A) r) (ord : IsOrd u) :
    Grafted D u p₀ f l₀ r p₄ l₄ e p₂ W₀ l₂ := by
  obtain ⟨_,p⟩ := sf.total _ pos
  refine ⟨frm,.inl ((sf.above p ord frm.tree.ord).up frm.tree.ord (sf.into p).2),
    sf,same,?_,fun t a => (lab _ _ _ t).mp a⟩
  intro i v z t
  by_cases eq : i = zero A
  · subst i
    rw [att.1 _ _ t]
    exact ⟨fun a => .inl ⟨tree.empty pos,a⟩,
      fun a => (a.resolve_right (fun ⟨_,q,_⟩ => tree.empty pos _ q)).2⟩
  rw [att.2 _ _ _ t eq]
  obtain ⟨_,w⟩ := root _ (sf.into t).1 eq
  exact ⟨Or.inr,fun t => t.resolve_left (fun k => k.1 _ w)⟩

omit [Nonempty N] [Nonempty R] in
theorem GraftWords.at_offset (sm : SumScale u r g e) (ord : IsOrd r)
    (wd : GraftWords f W₂ u g a h e W₀) (t : Offset g i v) (p : lookup W₀ v y) :
    ∃ w, lookup W₂ i w ∧ Bind (Offset g) a w h y := by
  have left := offset_suffix s sm
  obtain ⟨_,_,q,l,m⟩ := ((Exact.get wd).mp p).2.resolve_left (fun x => left.lower t x.1)
  obtain rfl := left.injective ord t q
  exact ⟨_,l,m⟩

#print axioms Grafted.of_full
#print axioms GraftWords.at_offset

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
