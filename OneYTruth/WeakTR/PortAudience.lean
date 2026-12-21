import OneYTruth.WeakTR.PortWakeSpine

/-! §6.1. The visible columns are exactly the complement of the sleeping intervals, with their true labels. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


structure Audience (k : ℕ) (D : Class₂ A) (reds d p l e q w t : Obj A) : Prop where
  spine : Spine D d p e q
  showAt : ∀ v, (∃ i, D i v) ↔ mem v e ∧ ¬Dormant k e q w t reds v
  label : ∀ {i v m}, D i v → MarkAt t v m → MarkAt l i m

variable (vis : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (au : Audience k₀ D reds d p₀ l₀ e p₁ f' l₁)
include au
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Audience.not_asleep (p : D i v) : ¬Dormant k₀ e p₁ f' l₁ reds v :=
  ((au.showAt _).mp ⟨_,p⟩).2

theorem Audience.first (n : mem (zero A) e) : ∃ i, D i (zero A) := by
  refine (au.showAt _).mpr ⟨n,?_⟩
  rintro ⟨_,_,_,_,l,_⟩
  exact SetTree.zero _ _ l

include vis raw

theorem Audience.is_zero (p : D i v) : i = zero A ↔ v = zero A := by
  constructor
  · intro h
    subst i
    by_contra t
    have z := (at_zero (member_ord raw.tree.ord (au.spine.ends p).2)).resolve_left (Ne.symm t)
    obtain ⟨_,q⟩ := au.first (raw.tree.ord.1 _ (au.spine.ends p).2 _ z)
    exact SetTree.zero _ _ ((au.spine.lt q p).mpr z)
  intro h
  subst v
  by_contra t
  have z := (at_zero (member_ord vis.tree.ord (au.spine.ends p).1)).resolve_left (Ne.symm t)
  obtain ⟨_,q⟩ := au.spine.all _ (vis.tree.ord.1 _ (au.spine.ends p).1 _ z)
  exact SetTree.zero _ _ ((au.spine.lt q p).mp z)

omit vis in
theorem Audience.ordinary (m : mem v e) (n : Ordinary l₁ v) : ∃ i, D i v :=
  (au.showAt _).mpr ⟨m,fun h => h.off raw n⟩

omit raw in
theorem Audience.end_at (p : D i v) (n : Rest e p₁ f' l₁ v k₀ z)
    (r : mem v reds) (h : Register.Later z e) : Register.Later i d := by
  refine ⟨(au.spine.ends p).1,?_⟩
  intro j m
  obtain ⟨_,k⟩ := au.spine.all _ m
  rcases SetTree.Build.compare _ _ (member_ord vis.tree.ord m)
    (member_ord vis.tree.ord (au.spine.ends p).1) with t|t|t
  · exact .inl t
  · exact .inr t
  exact (au.not_asleep k ⟨_,_,r,n,(au.spine.lt p k).mp t,h.2 _ (au.spine.ends k).2⟩).elim
end

include vis raw

theorem Audience.bare_of (p : D i v) (t : Register.Later i d)
    (h : ∀ z, Trace (lookup p₁) v z → MarkAt l₁ z (zero A)) : Bare d p₀ l₀ i := by
  refine ⟨t,?_⟩
  intro j q
  obtain ⟨_,r⟩ := au.spine.all _ (q.inside t.1 vis.tree.inside)
  exact au.label r (h _ (au.spine.up s vis.tree raw.tree p r q))

theorem Audience.bare (p : D i v) (h : Bare e p₁ l₁ v) : Bare d p₀ l₀ i :=
  au.bare_of s vis raw p (au.spine.last vis.tree p h.1) h.2

#print axioms Audience.bare
#print axioms Audience.end_at

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
