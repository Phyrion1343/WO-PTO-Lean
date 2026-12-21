import OneYTruth.WeakTR.PortColumns

/-! An actual direct issuance at a visible leaf with a parent, paid by a single delta of the simple game. -/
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

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.no_links (p : D i v) (n : ∀ j x, ¬Link f' j v x) :
    ∀ j x, ¬ Link f j i x := by
  intro j x w
  have l := pr.vis.tree.ord.1 _ (pr.spine.ends p).1 _ (pr.vis.prior _ _ _ w).2
  obtain ⟨_,q⟩ := pr.spine.all _ l
  exact n _ _ ((pr.columns.links pr.vis pr.raw p).mpr ⟨_,w,q⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.root (p : D i v) : i = zero A ↔ v = zero A := by
  constructor
  · intro h
    subst i
    rcases at_zero pr.raw.tree.ord with q|q
    · exact (SetTree.zero A _ (q.symm ▸ (pr.spine.ends p).2)).elim
    rcases pr.cover _ q with ⟨j,l⟩|⟨_,r⟩
    · rcases at_zero (member_ord pr.vis.tree.ord (pr.spine.ends l).1) with t|t
      · subst j
        exact pr.spine.single p l
      exact (SetTree.zero _ _ ((pr.spine.lt p l).mp t)).elim
    obtain ⟨_,t,_⟩ := r.1
    exact (SetTree.zero _ _ (r.after t)).elim
  rintro rfl
  rcases at_zero (member_ord pr.vis.tree.ord (pr.spine.ends p).1) with t|t
  · exact t.symm
  obtain ⟨_,l⟩ := pr.spine.all _ (pr.vis.tree.ord.1 _ (pr.spine.ends p).1 _ t)
  exact (SetTree.zero _ _ ((pr.spine.lt l p).mp t)).elim

variable (book : Register.Ledger J K scene b g t a h c) (z₀' : mem (zero A) a)
include book z₀'

theorem Projection.direct_charge
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (p : D i v) (tip₀ : Bare e p₁ l₁ v) (parent₀ : lookup p₁ v w)
    (n : ∀ j x, ¬Link f' j v x) (tgt : Framed z) (inside : mem z scene)
    (fr : Framed y) (k : ¬Bad J y) (r : Detached p₁ f' l₁ v z y)
    (L : Class₂ A) (b' : Obj A) :
    ∃ x, Project J scene g h a z x ∧ SimplePlay L b' (Diagram d p₀ f l₀) x :=
  pr.issue_step s book p tip₀ parent₀ cl nums
    (r.appended s pr.raw parent₀ fr) k inside tgt z₀'
    (.inl ⟨(tag₁₂ A).symm,pr.no_links p n⟩) L b'

#print axioms Projection.direct_charge

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
