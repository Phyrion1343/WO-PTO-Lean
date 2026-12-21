import OneYTruth.WeakTR.PortReplace

/-! Convert each isolated suffix action into one actual single-copy split, using the same ledger for all hosts. -/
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


variable (book : Register.Ledger J K scene b g t a h c) (z₀' : mem (zero A) a)
include book z₀'
variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

variable (old : Tip D p₀ e p₁ i u) (host : D i v)
    (tgt : Frame e' p₂ W₀ l₂)
    (same : Replaced u v p₁ f' l₁ p₂ W₀ l₂)
include old host tgt same

omit z₀' in
theorem Projection.advance
    (l : Le u e') (ex : Exposed d p₀ l₀ i n₀)
    (r : Bill J scene g h a x m n₀)
    (q : EndsIn u v e' p₂ W₀ l₂ y) (step : J x y)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (inside : mem (Diagram e' p₂ W₀ l₂) scene)
    (k : MarkedBy e' l₂ a) (L : Class₂ A) (o b' : Obj A) :
    ∃ z, Project J scene g h a (Diagram e' p₂ W₀ l₂) z ∧
      RunMove L o b' (Diagram d p₀ f l₀) z := by
  have new₀ := old.replace s pr.spine pr.vis.tree pr.raw.tree tgt.tree host same.parent l q
  have w := l.down tgt.tree.ord (old.host host)
  obtain ⟨_,m'⟩ := tgt.mark w
  have b := q.inside s cl nums tgt inside
  obtain ⟨_,c',v'⟩ := q.charge s book new₀ (k.2.2 _ _ w m') r step b
  obtain ⟨_,t,h₀,move⟩ := paid_step s pr.vis ex v' L o b'
  exact ⟨_,(pr.replace s old host tgt new₀ same h₀ t m' c').code s,move⟩

omit old tgt same book z₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.current (k : Hidden D p₀ p₁ i w) (n : mem w e)
    (m₀ : MarkAt l₁ v m) (n₀' : MarkAt l₀ i n₀) :
    ∃ x, Occupies D p₀ i v e p₁ f' l₁ x ∧ Bill J scene g h a x m n₀ := by
  exact (pr.charge host m₀ n₀').resolve_left (fun p => p.2 _ n k)

omit old tgt same in
theorem Projection.active (q : Register.Later w e) (k : Hidden D p₀ p₁ i w)
    (below : ∀ z, Trace (lookup p₁) v z → MarkAt l₁ z (zero A)) :
    ∃ n x u, Exposed d p₀ l₀ i n ∧ Bill J scene g h a x (zero A) n ∧
      Tip D p₀ e p₁ i u ∧ EndsIn u v e p₁ f' l₁ x := by
  obtain ⟨n,t⟩ := pr.vis.mark (pr.spine.ends host).1
  have ex := pr.hidden_work s book z₀' host q k t below
  obtain ⟨x,occ,r⟩ := pr.current host k q.1 (below _ (.refl _ _)) t
  obtain ⟨u,tip,e⟩ := occ.tip s pr.spine pr.vis.tree pr.raw.tree q k
  exact ⟨n,x,u,ex,r,tip,e⟩

#print axioms Projection.advance
#print axioms Projection.active

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
