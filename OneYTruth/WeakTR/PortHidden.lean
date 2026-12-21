import OneYTruth.WeakTR.PortSpine

/-! A hidden last-child forest is assigned to its nearest visible parent. All the visible descendants precede it. -/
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


def Hidden (D : Class₂ A) (p q i w : Obj A) :=
  (∃ u, D i u ∧ Trace (lookup q) w u) ∧
  (∀ j v, D j v → Trace (lookup q) w v → Trace (lookup p) i j) ∧
  ∀ j v, D j v → Trace (lookup p) j i → mem v w

namespace Hidden
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem after (h : Hidden D p₀ p₁ i w) (b : D i v) : mem v w :=
  h.2.2 _ _ b (.refl _ _)

variable (sp : Spine D d p₀ e p₁)
include sp

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem toward (h : Hidden D p₀ p₁ i w) (b : D i v) :
    Trace (lookup p₁) w v := by
  obtain ⟨u,t,r⟩ := h.1
  exact sp.single t b ▸ r

variable (vis : Preorder (lookup p₀) d) (raw : Preorder (lookup p₁) e)
include vis raw

theorem ancestry (h : Hidden D p₀ p₁ i w) (b : D j v) :
    Trace (lookup p₁) w v ↔ Trace (lookup p₀) i j := by
  obtain ⟨u,t,r⟩ := h.1
  exact ⟨h.2.1 _ _ b,fun k => r.trans (sp.up s vis raw t b k)⟩

theorem not_visible (h : Hidden D p₀ p₁ i w) (b : D j w) : False := by
  obtain ⟨u,t,r⟩ := h.1
  exact SetTree.irrefl _ (h.2.2 _ _ b (sp.down s vis raw b t r))

theorem unique (h : Hidden D p₀ p₁ i w) (k : Hidden D p₀ p₁ j w) : i = j := by
  obtain ⟨u,t,r⟩ := h.1
  obtain ⟨v,l,y⟩ := k.1
  have a := (sp.ends t).1
  have b := (sp.ends l).1
  have m := (h.ancestry s sp vis raw l).mp y
  have n := (k.ancestry s sp vis raw t).mp r
  exact (n.le s vis.inside b (member_ord vis.ord b) (fun _ _ g z => vis.back g z)).same
    (m.le s vis.inside a (member_ord vis.ord a) (fun _ _ g z => vis.back g z))
    (member_ord vis.ord b)

/-- A cut made before a visible column takes either every column of a
particular hidden forest or none. Its side is decided in the visible tree. -/
theorem cut (h : Hidden D p₀ p₁ i w) (a : mem w e) (b : D j v) :
    mem w v ↔ mem i j ∧ ¬ Trace (lookup p₀) j i := by
  obtain ⟨u,t,r⟩ := h.1
  have m := h.after t
  have o := member_ord raw.ord (sp.ends b).2
  constructor
  · intro l
    refine ⟨(sp.lt t b).mpr (o.1 _ l _ m),fun k => ?_⟩
    exact SetTree.irrefl _ (o.1 _ l _ (h.2.2 _ _ b k))
  rintro ⟨g,z⟩
  rcases SetTree.Build.compare _ _ (member_ord raw.ord a) o with l|l|l
  · exact l
  · subst v
    exact (h.not_visible s sp vis raw b).elim
  exact (z (sp.down s vis raw b t (raw.trace_interval s a r (.inl l)
    (.inl ((sp.lt t b).mp g))))).elim

theorem uncut (h : Hidden D p₀ p₁ i w) (k : Hidden D p₀ p₁ i z)
    (a : mem w e) (c : mem z e) (b : D j v) : mem w v ↔ mem z v :=
  (h.cut s sp vis raw a b).trans (k.cut s sp vis raw c b).symm
end Hidden

#print axioms Hidden.unique
#print axioms Hidden.uncut

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
