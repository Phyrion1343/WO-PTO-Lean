import OneYTruth.WeakTR.PortMirrorHot

/-! Pulling exposed and bare nodes back through the attached suffix. -/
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


variable (sf : Suffix D u d e) (last₀ : D i z) (o : IsOrd d)
include sf last₀ o

variable (pack : Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁)
include pack

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.lookup_at (m : D j w) (b : mem v u) :
    lookup p₁ z w ↔ lookup p₀ i j := by
  rw [pack.parent last₀]
  refine ⟨?_,fun t => .inr ⟨_,t,m⟩⟩
  rintro (⟨_,rfl⟩|⟨_,k,p⟩)
  · exact (sf.lower m b).elim
  exact sf.injective o p m ▸ k

omit o in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.outer (n : mem w u) (b : w ≠ v) : ¬ lookup p₁ z w := by
  intro h
  rcases (pack.parent last₀).mp h with ⟨_,p⟩|⟨_,_,p⟩
  · exact b p
  exact sf.lower p n

omit o in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.bare (h : Bare e p₁ l₁ z) (b : Frame d p₀ f l₀)
    (r : Frame e p₁ f' l₁) (t : ∀ j w, D j w → Trace (lookup p₀) i j → Trace (lookup p₁) z w) :
    Bare d p₀ l₀ i := by
  refine ⟨sf.last last₀ b.tree.ord h.1,?_⟩
  intro j p
  obtain ⟨w,m⟩ := sf.total _ (p.inside (sf.into last₀).1 b.tree.inside)
  obtain ⟨_,k,l⟩ := b.mark (sf.into m).1
  have eq := MarkAt.unique r.data.single ⟨_,pack.label m l⟩ (h.2 _ (t j w m p))
  exact eq ▸ (show MarkAt l₀ j _ from ⟨k,l⟩)

omit o in
theorem Mirrored.climb (b : Frame d p₀ f l₀) (r : Frame e p₁ f' l₁)
    (m : D j w) (t : Trace (lookup p₀) i j) : Trace (lookup p₁) z w := by
  refine t.lift s (D:=D) b.tree.inside (sf.into last₀).1 b.tree.low sf.low r.tree.low
    sf.single last₀ m ?_
  intro x y z n k _ _ l
  obtain ⟨_,p⟩ := sf.total y (b.tree.inside _ _ n k)
  exact ⟨_,p,.edge ((pack.parent l).mpr (.inr ⟨_,k,p⟩))⟩


omit sf last₀ o pack in
theorem Mirrored.exposed (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁) (lim : Le u e)
    (host : mem v u) (q : Exposed e p₁ l₁ z m) : Exposed d p₀ l₀ i m := by
  obtain ⟨⟨w,l,r⟩,x,m',h⟩ := q
  have n : ¬ mem w u := fun k =>
    sf.lower last₀ (Le.up (l.2 _ (sf.into last₀).2) (lim.ord raw.tree.ord) k)
  obtain ⟨a,b⟩ := (sf.cover w l.1).resolve_left n
  have under := sf.no_host (lim.ord raw.tree.ord) host
  have label {j t m} (p : D j t) (k : MarkAt l₁ t m) : MarkAt l₀ j m := by
    obtain ⟨_,y⟩ := k
    exact ⟨_,pack.label_back src.tables raw p y⟩
  refine ⟨⟨_,sf.last b src.tree.ord l,pack.path s src.tables raw under b last₀ r⟩,
    label last₀ x,m',?_⟩
  intro j x k
  obtain ⟨_,p⟩ := pack.all _ (x.inside (pack.ends last₀).1 src.tree.inside)
  exact label p (h _ (pack.climb s sf last₀ src raw p x)
    (by rintro rfl; exact k (sf.injective src.tree.ord p last₀)))

#print axioms Mirrored.exposed

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
