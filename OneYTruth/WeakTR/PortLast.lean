import OneYTruth.WeakTR.PortHidden
import OneYTruth.WeakTR.PortVisible

/-! Rightmost visible and hidden actions respect exposed ancestor marks. -/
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


namespace Spine
variable (sp : Spine D d p₀ e p₁)
    (vis : Preorder (lookup p₀) d) (raw : Preorder (lookup p₁) e)
include sp vis raw

omit raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem last (a : D i v) (m : Register.Later v e) : Register.Later i d := by
  refine ⟨(sp.ends a).1,?_⟩
  intro j q
  obtain ⟨w,b⟩ := sp.all j q
  rcases m.2 _ (sp.ends b).2 with t|t
  · exact .inl ((sp.lt b a).mpr t)
  subst w
  exact .inr (sp.inj vis.ord b a)

omit sp vis in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem clean (a : D i v) (m : Register.Later v e)
    (h : Trace (lookup p₀) i j) (b : mem w e) (r : Hidden D p₀ p₁ j w) : False := by
  have l := r.2.2 _ _ a h
  exact SetTree.irrefl _ (Le.down (m.2 _ b) (member_ord raw.ord m.1) l)

theorem under_last (a : D i v) (h : Trace (lookup p₁) w v) (m : Register.Later w e)
    (n : Register.Later j d) : Trace (lookup p₀) j i := by
  obtain ⟨z,t⟩ := sp.all _ n.1
  exact sp.down s vis raw t a (raw.trace_interval s m.1 h (m.2 _ (sp.ends t).2)
    (sp.le a t (n.2 _ (sp.ends a).1)))

theorem no_older (a : D i v) (h : Trace (lookup p₁) w v) (m : Register.Later w e)
    (n : Trace (lookup p₀) i j) (k : i ≠ j)
    (b : mem z e) (r : Hidden D p₀ p₁ j z) : False := by
  have t := raw.trace_interval s m.1 h (m.2 _ b) (.inl (r.2.2 _ _ a n))
  have u := r.2.1 _ _ a t
  have l := (sp.ends a).1
  have p := n.inside l vis.inside
  exact k ((u.le s vis.inside p (member_ord vis.ord p) (fun _ _ g t => vis.back g t)).same
    (n.le s vis.inside l (member_ord vis.ord l) (fun _ _ g t => vis.back g t))
    (member_ord vis.ord p))

theorem hidden_suffix (m : Register.Later w e) (r : Hidden D p₀ p₁ i w)
    (q : mem z e) (t : Le v z) (a : mem v e) (p : Hidden D p₀ p₁ i v) :
    Hidden D p₀ p₁ i z := by
  obtain ⟨u,b,h⟩ := r.1
  have k := (t.down (member_ord raw.ord q) (p.after b))
  refine ⟨⟨_,b,raw.trace_interval s m.1 h (m.2 _ q) (.inl k)⟩,?_,?_⟩
  · intro j y l n
    rcases SetTree.Build.compare _ _ (member_ord raw.ord (sp.ends l).2) (member_ord raw.ord a)
      with c|c|c
    · exact p.2.1 _ _ l (raw.trace_interval s q n t (.inl c))
    · subst y
      exact (p.not_visible s sp vis raw l).elim
    have u := sp.down s vis raw l b (raw.trace_interval s m.1 h (m.2 _ (sp.ends l).2)
      (.inl ((member_ord raw.ord (sp.ends l).2).1 _ c _ (p.after b))))
    exact (SetTree.irrefl _ ((member_ord raw.ord a).1 _ (p.2.2 _ _ l u) _ c)).elim
  intro j y l n
  exact t.down (member_ord raw.ord q) (p.2.2 _ _ l n)

end Spine
#print axioms Spine.hidden_suffix
#print axioms Spine.no_older

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
