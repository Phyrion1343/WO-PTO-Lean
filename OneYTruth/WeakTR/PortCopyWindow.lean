import OneYTruth.WeakTR.PortChildForest

/-! Both legal windows carry a hidden last-child forest on the same side as its owner. -/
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


structure CopyWindow (D : Class₂ A) (d d' p x x' u u' : Obj A) : Prop where
  cut : D x x'
  active : ∃ v, Register.Later v d' ∧ Trace (lookup p) v x'
  endpt : (u = d ∧ u' = d') ∨ D u u' ∧ Register.Later u' d'

variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CopyWindow.block : BlockMap D x u x' u' := by
  rcases cw.endpt with ⟨rfl,rfl⟩|⟨q,_⟩
  · exact pr.spine.whole cw.cut
  exact pr.spine.block pr.vis.tree.ord cw.cut q

omit pr in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CopyWindow.limit : Le u' d' :=
  cw.endpt.elim (fun t => .inr t.2) (fun t => .inl t.2.1)

theorem CopyWindow.keep (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    mem z u' ∧ mem i u := by
  obtain ⟨v,t,_⟩ := q.1
  rcases cw.endpt with ⟨rfl,rfl⟩|⟨p,r⟩
  · exact ⟨n,(pr.spine.ends t).1⟩
  have l := (r.2 _ n).resolve_right (by
    rintro rfl
    exact q.not_visible s pr.spine pr.vis.tree pr.raw.tree p)
  exact ⟨l,((q.cut s pr.spine pr.vis.tree pr.raw.tree n p).mp l).1⟩

theorem CopyWindow.before (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    mem z x' ↔ mem i x := by
  obtain ⟨_,r,t⟩ := cw.active
  rw [q.cut s pr.spine pr.vis.tree pr.raw.tree n cw.cut]
  refine ⟨And.left,fun l => ⟨l,fun v => ?_⟩⟩
  exact pr.spine.no_older s pr.vis.tree pr.raw.tree cw.cut t r v
    (by rintro rfl; exact SetTree.irrefl _ l) n q

theorem CopyWindow.side (q : Hidden D p₀ p₁ i z) (n : mem z d') :
    Le x' z ↔ Le x i := by
  obtain ⟨v,t,_⟩ := q.1
  constructor
  · intro l
    rcases SetTree.Build.compare _ _ (member_ord pr.vis.tree.ord (pr.spine.ends cw.cut).1)
        (member_ord pr.vis.tree.ord (pr.spine.ends t).1) with a|a|a
    · exact .inl a
    · exact .inr a
    exact (opposite (member_ord pr.raw.tree.ord n) l ((cw.before s pr q n).mpr a)).elim
  exact fun l => .inl ((pr.spine.le cw.cut t l).up
    (member_ord pr.raw.tree.ord n) (q.after t))

#print axioms CopyWindow.side

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
