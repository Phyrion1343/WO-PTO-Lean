import OneYTruth.WeakTR.PortBlockOrder

/-! Bottom edges after a positive copy. The first position of a new block takes the payer's bottom parent in the preceding copy. -/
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

def Bottom (K : Class₂ A) (g x u v w : Obj A) :=
  ∃ k i, lookup g (pair k i) v ∧
    (((k = zero A ∨ i ≠ x) ∧ ∃ y, K i y ∧ lookup g (pair k y) w) ∨
     (i = x ∧ ∃ j y, Register.Later j k ∧ K u y ∧ lookup g (pair j y) w))

theorem bottom_low (w : WRel K) (g x u : Obj A) : WRel (Bottom K g x u) := by
  intro X Γ v z a b
  refine exObj s ?_
  intro Y Δ π m k y
  refine exObj s ?_
  intro Z Θ ρ n i r
  let l := (m.trans n).ground B
  let k₀ := y.comp (n.ground B)
  refine (Defined.arithmetic s ((Expr.const _ g).entry (k₀.pair r) (a.comp l))).and
    (Defined.or (Defined.and (Defined.arithmetic s ((k₀.eq (.const _ (zero A))).or
      (r.eq (.const _ x)).neg)) (exObj s ?_))
      (Defined.and (Defined.arithmetic s (r.eq (.const _ x))) (exObj s ?_)))
  · intro U Λ τ f j t
    let p := f.ground B
    exact (w (r.comp p) t).and (Defined.arithmetic s
      ((Expr.const _ g).entry ((k₀.comp p).pair t) ((b.comp l).comp p)))
  intro U Λ τ f j t
  refine exObj s ?_
  intro V Ψ ψ o y z
  let p := (f.trans o).ground B
  let j₀ := t.comp (o.ground B)
  exact (Register.later_def s j₀ (k₀.comp p)).and
    ((w (.const _ u) z).and (Defined.arithmetic s
      ((Expr.const _ g).entry (j₀.pair z) ((b.comp l).comp p))))


variable (b₀' : Preorder K d) (r₀ : AddressMap x u a b g e h)
    (u₀' : mem u d) (q₀' : Trace K u x)
include b₀' r₀ u₀' q₀'

omit u₀' q₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bottom_single : Single (Bottom K g x u) := by
  rintro i v w ⟨_,_,p,r⟩ ⟨_,_,q,t⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p q)
  rcases r with ⟨a,_,c,v⟩|⟨d,_,_,a,c,v⟩ <;>
    rcases t with ⟨b,_,l,w⟩|⟨f,_,_,b,l,w⟩
  · obtain rfl := b₀'.single c l
    exact r₀.pos.domain.single v w
  · exact a.elim (fun e => (SetTree.zero _ _ (e ▸ b.1)).elim) (fun e => (e f).elim)
  · exact b.elim (fun e => (SetTree.zero _ _ (e ▸ a.1)).elim) (fun e => (e d).elim)
  obtain rfl := before_eq a b
  obtain rfl := b₀'.single c l
  exact r₀.pos.domain.single v w

omit q₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bottom_back (q : Bottom K g x u v w) : mem w v := by
  obtain ⟨_,_,p,⟨_,_,l,w⟩|⟨_,_,_,l,_,w⟩⟩ := q
  · have n := (r₀.coordinates p).2.1
    exact (r₀.lt w p).mpr (.inr ⟨rfl,b₀'.back (b₀'.ord.1 _ u₀' _ n) l⟩)
  exact (r₀.lt w p).mpr (.inl l.1)

omit q₀' in
theorem bottom_row : Row (Bottom K g x u) e :=
  ⟨r₀.pos.ordinal r₀.order,bottom_low s b₀'.low _ _ _,
    bottom_single b₀' r₀,fun _ _ _ p => bottom_back b₀' r₀ u₀' p⟩

#print axioms bottom_row
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
