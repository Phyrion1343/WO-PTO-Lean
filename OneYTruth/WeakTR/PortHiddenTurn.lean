import OneYTruth.WeakTR.PortAttachedDivide

/-! An internal move advances the actual recorded history. The exposed owner takes one strictly lowering single-copy step. -/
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


variable (pr₀ : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr₀

theorem Projection.descendant (k : Hidden D p₀ p₁ i z) (m : mem w e)
    (q : Trace (lookup p₁) w z) : Hidden D p₀ p₁ i w := by
  obtain ⟨v,p,h⟩ := k.1
  have tr := pr₀.raw.tree
  have vis := pr₀.vis.tree
  have sp := pr₀.spine
  have r := q.trans h
  have l := q.le s tr.inside m (member_ord tr.ord m) (fun _ _ a b => tr.back a b)
  refine ⟨⟨_,p,r⟩,?_,fun _ _ b t => l.down (member_ord tr.ord m) (k.2.2 _ _ b t)⟩
  intro j u a t
  rcases SetTree.Build.compare _ _ (member_ord tr.ord (sp.ends a).2)
    (member_ord tr.ord (q.inside m tr.inside)) with f|f|f
  · exact k.2.1 _ _ a (tr.trace_interval s m t l (.inl f))
  · subst u
    exact (k.not_visible s sp vis tr a).elim
  have y := tr.trace_interval s m r (t.le s tr.inside m
    (member_ord tr.ord m) (fun _ _ a b => tr.back a b))
    (.inl ((member_ord tr.ord (sp.ends a).2).1 _ f _ (k.after p)))
  exact (SetTree.irrefl _ ((member_ord tr.ord (sp.ends a).2).1 _ f _
    (k.2.2 _ _ a (sp.down s vis tr a p y)))).elim

omit pr₀
variable {o o' : Obj A}
variable (pr : Projection (RunMove J o r) D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (RunMove J o r) K scene b g t a h c) (z₀' : mem (zero A) a)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene) (free₀ : o ≠ tag₁ A)
    (tgt : Framed y) (inside : mem y scene)
    (mark : ∀ e p w l, y = Diagram e p w l → MarkedBy e l a)
include pr book z₀' cl nums free₀ tgt inside mark

omit z₀' free₀ in
theorem Projection.internal (host : D i v) (old : Tip D p₀ e p₁ i u)
    (ex : Exposed d p₀ l₀ i n₀) (rc : Bill (RunMove J o r) scene g h a x m n₀)
    (k : InternalStep (RunMove J o r) u v p₁ f' l₁ x y)
    (L : Class₂ A) (o' a' : Obj A) :
    ∃ z, Project (RunMove J o r) scene g h a y z ∧ RunMove L o' a' (Diagram d p₀ f l₀) z := by
  obtain ⟨_,_,_,_,_,rfl,l,repl,en,step⟩ := k
  exact pr.advance s book old host (Framed.unpack.mp tgt) repl l ex rc en step cl nums
    inside (mark _ _ _ _ rfl) L o' a'

theorem Projection.hidden_turn (k : Hidden D p₀ p₁ i z) (tip : Bare e p₁ l₁ z)
    (q : BareMove o e p₁ f' l₁ z y ∨ Act J o r p₁ f' l₁ z y)
    (L : Class₂ A) (o' a' : Obj A) :
    ∃ z, Project (RunMove J o r) scene g h a y z ∧ RunMove L o' a' (Diagram d p₀ f l₀) z := by
  obtain ⟨_,host,t⟩ := k.1
  obtain ⟨_,_,_,ex,rc,old,_,_,_,_,_,rfl,src,pack,sf⟩ :=
    pr.active s book z₀' host tip.1 k (fun _ l => tip.2 _ (t.trans l))
  obtain ⟨_,b⟩ := (sf.cover _ tip.1.1).resolve_left ((old.range _ tip.1.1).mp k)
  exact pr.internal s book cl nums tgt inside mark host old ex rc
    (pack.turn s sf b src pr.raw old.limit (old.host host) tip free₀ cl nums q tgt) L o' a'

#print axioms Projection.hidden_turn

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
