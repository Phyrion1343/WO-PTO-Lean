import OneYTruth.WeakTR.PortAppendEdges

/-! Real addresses in an installed template refer only to the retained forest or to earlier template columns. -/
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

variable (sm : SumScale u r g e) (lg : SumScale u' r g' e') (ord : IsOrd r)
    (src : Frame d p₀ f l₀) (col : Columns D d f l₀ d' f' l₁)
    (end₀ : D u u') (lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w))
include sm lg ord src col end₀ lt
variable {l₄ : Obj A}
variable (ed : GraftEdges p₀ p₄ u g p₂) (lab : GraftData l₀ l₄ u g e l₂)
    (wd : GraftWords f W₂ u g a h e W₀)
    (ed' : GraftEdges p₁ p₄ u' g' p₃) (lab' : GraftData l₁ l₄ u' g' e' l₃)
    (wd' : GraftWords f' W₂ u' g' a h' e' W₁)
include ed lab wd ed' lab' wd'

omit lg ord col end₀ lt ed lab ed' lab' wd' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem GraftWords.closed (m : lookup f u h) (all₀ : ∀ j, mem j e → ∃ v, D j v)
    (t : lookup W₀ i y) : OnLetters D y := by
  have before {i w} (n : Le i u) (v : lookup f i w) : OnLetters D w := by
    obtain ⟨_,_,b⟩ := src.words.2 _ _ v
    intro j k x l
    have r := (src.prior _ _ _ ⟨_,v,_,_,l,(b.limits l).2.1,.inr rfl⟩).2
    exact all₀ _ (sm.start.down sm.ord (n.down (sm.start.ord sm.ord) r))
  rcases ((Exact.get wd).mp t).2 with ⟨l,t⟩|⟨_,_,_,_,p⟩
  · exact before (.inl l) t
  exact p.closed (fun _ _ q => all₀ _ (sm.bound q).2.2) (before (.inr rfl) m)

omit ord in
theorem AppendMap.words (tm : Template a r p₄ W₂ l₄)
    (m : lookup f u h) (m' : lookup f' u' h')
    (t : AppendMap D u g g' i v) (p : lookup W₀ i y) (q : lookup W₁ v z) :
    Transport Eq (AppendMap D u g g') y z := by
  have frm := tm.2.2.1
  have o := frm.tree.ord
  rcases t with ⟨k,t⟩|⟨_,t,l⟩
  · exact AppendMap.old s sm lg o src col end₀ (.inl k) t
      (((graft_preserved s sm ed lab wd).word k).mp p)
      (((graft_preserved s lg ed' lab' wd').word ((lt _ _ _ _ t end₀).mp k)).mp q)
  have x := offset_suffix s sm
  have x' := offset_suffix s lg
  obtain ⟨_,_,r,w,b⟩ := ((Exact.get wd).mp p).2.resolve_left (fun h => x.lower t h.1)
  obtain ⟨_,_,r',w',b'⟩ := ((Exact.get wd').mp q).2.resolve_left (fun h => x'.lower l h.1)
  obtain rfl := x.injective o t r
  obtain rfl := x'.injective o l r'
  obtain rfl := frm.full.single w w'
  obtain ⟨_,_,a₀⟩ := frm.words.2 _ _ w
  exact b.rename s a₀ b' (graft_defined tm sm w) (graft_defined tm lg w)
    (AppendMap.single s sm lg o col) (fun _ _ _ t l => .inr ⟨_,t,l⟩)
    (AppendMap.old s sm lg o src col end₀ (.inr rfl) end₀ m m')

#print axioms AppendMap.words
#print axioms GraftWords.closed

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
