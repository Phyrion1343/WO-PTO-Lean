import OneYTruth.WeakTR.PortSplice

/-! Position-wise substitution of one formal interval. Interior addresses have already been put in their own namespace. No prefix ends are changed by the coincidence of values. -/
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

variable {w' h h' h₀ h₁ p₀ p₁ : Obj A}

/-- Real front f, private tail g, formal positions (r,e]. The host
is queried by absolute index. An empty formal interval also works. -/
def Plug (f g h r e w : Obj A) :=
  ∃ u v, Restrict h r e u ∧ Join f u v ∧ Join v g w

theorem plug (x : Word (zero A) r f) (y : Word e d g)
    (p : Word (zero A) b h) (l : Le r e) (q : Le e b) :
    ∃ w, Word (zero A) d w ∧ Plug f g h r e w := by
  obtain ⟨u,t,k⟩ := restrict s p x.order l q
  obtain ⟨v,x',c⟩ := join s x t
  obtain ⟨w,m,n⟩ := join s x' y
  exact ⟨_,m,u,v,k,c,n⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plug.unique (p : Plug f g h r e w) (q : Plug f g h r e w') : w = w' := by
  obtain ⟨_,_,x,y,z⟩ := p
  obtain ⟨_,_,x',y',z'⟩ := q
  obtain rfl := x.unique x'
  obtain rfl := y.unique y'
  exact z.unique z'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plug.read (p : Word (zero A) b h) (q : Le e b) (t : Plug f g h r e w) :
    AtPos w i x ↔ (AtPos f i x ∨ Span r e i ∧ AtPos h i x) ∨ AtPos g i x := by
  obtain ⟨u,v,x,y,z⟩ := t
  rw [z.read,y.read,x.at_pos p (q.ord p.finish)]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plug.absolute (a : Word (zero A) r f) (g₀ : Word e d g)
    (p : Word (zero A) b h) (q : Le e b) (t : Plug f g h r e w)
    (l : Span r e i) : AtPos w i x ↔ AtPos h i x := by
  rw [t.read p q,or_iff_left,or_iff_right,and_iff_right l]
  · rintro ⟨_,_,k⟩
    exact opposite a.finish (a.span k).2 l.1
  rintro ⟨_,_,k⟩
  exact opposite (q.ord p.finish) l.2 (g₀.span k).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plug.private_segment (p : Word (zero A) b h) (a : Word (zero A) r f)
    (q : Le e b) (m : Le r e) (t : Plug f g h r e w) (l : mem e i) :
    Part w i u v x ↔ Part g i u v x := by
  obtain ⟨u',v',x',y',z'⟩ := t
  rw [z'.part,y'.part]
  refine or_iff_right ?_
  intro k
  have y : AtPos v' i x := ⟨_,_,y'.part.mpr k⟩
  rcases y'.read.mp y with ⟨_,_,r⟩|s
  · exact opposite (q.ord p.finish) (Le.chain (a.span r).2 m (q.ord p.finish)) l
  exact opposite (q.ord p.finish) ((x'.at_pos p (q.ord p.finish)).mp s).1.2 l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plug.front_segment (p : Word (zero A) b h) (g₀ : Word e d g)
    (q : Le e b) (m : Le r e) (t : Plug f g h r e w) (l : Le i r) :
    Part w i u v x ↔ Part f i u v x := by
  obtain ⟨u',v',x',y',z'⟩ := t
  rw [z'.part,y'.part,or_iff_left,or_iff_left]
  · intro k
    have y : AtPos u' i x := ⟨_,_,k⟩
    exact opposite (m.ord (q.ord p.finish)) l ((x'.at_pos p (q.ord p.finish)).mp y).1.1
  intro k
  exact opposite (q.ord p.finish) (l.chain m (q.ord p.finish)) (g₀.span k).1

theorem plug_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l)
    (d : Shown B Γ α) (w : Shown B Γ β) (u : Shown B Γ γ) :
    Defined B Γ (fun z => Plug (p z) (q z) (l z) (α z) (β z) (γ z)) := by
  refine exObj s ?_
  intro Y Δ π m x t
  refine exObj s ?_
  intro Z Θ ρ n y k
  let r := (m.trans n).ground B
  let v := t.comp (n.ground B)
  exact (restrict_def s (c.comp r) (d.comp r) (w.comp r) v).and
    ((join_def s (a.comp r) v k).and (join_def s k (b.comp r) (u.comp r)))

#print axioms plug
#print axioms Plug.absolute
#print axioms Plug.private_segment
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
