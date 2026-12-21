import OneYTruth.WeakTR.PortSeparateDrop

/-! Matching two layouts at equal copy numbers. This is the common positional part of ordinary, heated, and sibling copies. -/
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


structure BlockMap (D : Class₂ A) (x u y v : Obj A) : Prop where
  low : WRel D
  single : Single D
  all : ∀ i, mem i u → ∃ j, D i j
  into : ∀ {i j}, D i j → mem i u → mem j v
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)
  cut : D x y

def Twin (D : Class₂ A) (g h v w : Obj A) :=
  ∃ k i j, lookup g (pair k i) v ∧ lookup h (pair k j) w ∧ D i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Spine.whole (sp : Spine D d p₀ e p₁) (a : D x y) : BlockMap D x d y e :=
  ⟨sp.low,sp.single,sp.all,fun h _ => (sp.ends h).2,fun a b => sp.lt a b,a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Spine.block (sp : Spine D d p₀ e p₁)
    (o : IsOrd d) (a : D x y) (b : D u v) : BlockMap D x u y v := by
  refine ⟨sp.low,sp.single,?_,fun h => (sp.lt h b).mp,fun a b => sp.lt a b,a⟩
  exact fun _ m => sp.all _ (o.1 _ (sp.ends b).1 _ m)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.whole (sp : Suffix D u d e) (a : D x y) : BlockMap D x d y e :=
  ⟨sp.low,sp.single,sp.total,fun h _ => (sp.into h).2,fun a b => sp.lt a b,a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.block (sp : Suffix D r d e)
    (o : IsOrd d) (a : D x y) (b : D u v) : BlockMap D x u y v := by
  refine ⟨sp.low,sp.single,?_,fun h => (sp.lt h b).mp,fun a b => sp.lt a b,a⟩
  exact fun _ m => sp.total _ (o.1 _ (sp.into b).1 _ m)

theorem twin_low (k : WRel D) (g h : Obj A) : WRel (Twin D g h) := by
  intro X Γ x y a b
  refine exObj s ?_
  intro Y Δ π t z c
  refine exObj s ?_
  intro Z Θ ρ r i v
  refine exObj s ?_
  intro U Λ σ n j w
  let o := (t.trans (r.trans n)).ground B
  let m := c.comp ((r.trans n).ground B)
  let p := v.comp (n.ground B)
  exact (Defined.arithmetic s ((Expr.const _ g).entry (m.pair p) (a.comp o))).and
    ((Defined.arithmetic s ((Expr.const _ h).entry (m.pair w) (b.comp o))).and (k p w))

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.single : Single (Twin D g g') := by
  rintro v w z ⟨k,i,j,t,q,p⟩ ⟨_,_,_,t',q',p'⟩
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order t t')
  obtain rfl := win.single p p'
  exact lg.pos.domain.single q q'

omit win in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.ends (r : Twin D g g' v w) : mem v e ∧ mem w e' := by
  obtain ⟨_,_,_,t,q,_⟩ := r
  exact ⟨(sm.pos.onto _).mpr ⟨_,t⟩,(lg.pos.onto _).mpr ⟨_,q⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.lt (p : Twin D g g' i v) (q : Twin D g g' j w) :
    mem i j ↔ mem v w := by
  obtain ⟨_,_,_,r,t,u⟩ := p
  obtain ⟨_,_,_,r',t',u'⟩ := q
  rw [sm.lt r r',lg.lt t t']
  exact or_congr Iff.rfl (and_congr Iff.rfl (win.lt u u'))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Twin.all (v : Obj A) (m : mem v e) : ∃ w, Twin D g g' v w := by
  obtain ⟨_,q⟩ := (sm.pos.onto _).mp m
  obtain ⟨k,i,rfl,n,h,l⟩ := (sm.tiles _).mp (sm.pos.domain.domain q)
  obtain ⟨j,b⟩ := win.all i h
  have l' : k = zero A ∨ Le x' j := by
    rcases l with r|r|rfl
    · exact .inl r
    · exact .inr (.inl ((win.lt win.cut b).mp r))
    exact .inr (.inr (win.single win.cut b))
  obtain ⟨_,r,_⟩ := lg.total n (win.into b h) l'
  exact ⟨_,_,_,_,q,r,b⟩

#print axioms Twin.all
#print axioms Twin.lt

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
