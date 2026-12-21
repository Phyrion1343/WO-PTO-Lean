import OneYTruth.WeakTR.PortSinglePath

/-! The external parent 0 stays fixed in every batch. The visible range now starts at physical column 3. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
section
structure JointStep (M : ℕ) (ι ι' : N) (D : Class₂ A)
    (d p f l x u x' u' c a r b g e h b' g' e' h' : Obj A) : Prop where
  src : Matches ht₀ M ι D d p f l
  low : WRel D
  cut : D x x'
  last : D u u'
  mv : Motion ht₀ M ι ι' a r x' u' c
  sm : AddressMap x u c b g e h
  lg : AddressMap x' u' c b' g' e' h'

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h')
include jt

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.win : BlockMap D x u x' u' :=
  ⟨jt.low,jt.src.single,fun _ n => jt.src.all _ (jt.src.frm.tree.ord.1 _
    (jt.src.ends jt.last).1 _ n),fun h => (jt.src.order h jt.last).mp,
    fun p q => jt.src.order p q,jt.cut⟩

theorem JointStep.actual (z : Image g' k i v) : CopyTo ht₀ M ι₀ k i v :=
  (jt.mv.render s jt.lg).2 _ _ _ (jt.lg.origin s z)

theorem JointStep.ends (p : Twin D g g' i v) :
    mem i e ∧ Le (slot A 3) v ∧ mem v (width ht₀ A M ι₁) := by
  have l := Twin.ends jt.sm jt.lg p
  refine ⟨l.1,?_,(jt.mv.render s jt.lg).1 ▸ l.2⟩
  obtain ⟨k,y,z,t,q,m⟩ := p
  have lo := (jt.src.ends m).2.1
  rcases (jt.lg.coordinates q).2.2 with rfl|w
  · obtain rfl := jt.lg.pos.domain.single q (jt.lg.initial s (jt.lg.coordinates q).2.1)
    exact lo
  rcases at_zero ((jt.lg.coordinates q).1.ord jt.lg.count) with rfl|pos
  · obtain rfl := jt.lg.pos.domain.single q (jt.lg.initial s (jt.lg.coordinates q).2.1)
    exact lo
  have r := jt.lg.before s (jt.lg.original s (jt.lg.coordinates q).2.1)
    (jt.lg.origin s q) w (.inl pos)
  exact .inl (lo.up (member_ord (jt.lg.pos.ordinal jt.lg.order) l.2) r)

theorem JointStep.new_leg (z : D i j) (w : Image h k i v) (q : Le k c) (l : mem i u) :
    ∃ t, Twin D g g' v t ∧ CopyTo ht₀ M ι₀ k j t := by
  obtain ⟨_,y⟩ := jt.lg.full q (jt.win.into z l)
  exact ⟨_,Twin.copy s jt.sm jt.lg jt.win z w y,(jt.mv.render s jt.lg).2 _ _ _ y⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h')
include jt

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.base_copy (l : Le k c) : CopyTo ht₀ M ι₀ k (zero A) (zero A) :=
  jt.mv.freeze (jt.src.over_base jt.cut) l

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.side (p : D i j) (ok : k = zero A ∨ i ≠ x) : k = zero A ∨ j ≠ x' :=
  ok.imp_right (fun n eq => n (jt.src.inj (eq ▸ p) jt.cut))

theorem JointStep.bottom (ed : Forest.Edges p₀ g x u p₂) (path : Trace (lookup p₀) u x)
    (side : ∀ {k i v y w}, CopyTo ht₀ M ι₀ k i v → CopyTo ht₀ M ι₀ k y w →
      Le k c → mem i u' → (k = zero A ∨ i ≠ x') →
      Leg M ι₀ (zero A) i y → Leg M ι₁ (zero A) v w)
    (seam : ∀ {k k' v y w}, CopyTo ht₀ M ι₀ k x' v → CopyTo ht₀ M ι₀ k' y w →
      Le k c → Register.Later k' k → Leg M ι₀ (zero A) u' y → Leg M ι₁ (zero A) v w)
    (p : Twin D g g' i v) :
    Leg M ι₁ (zero A) v w ↔ ChildOf (Twin D g g') p₂ i w := by
  have all := Twin.all jt.sm jt.lg jt.win
  have goes : ∀ y, ChildOf (Twin D g g') p₂ i y → Leg M ι₁ (zero A) v y := by
    intro y h₀
    obtain ⟨k,j,j',t,q,b⟩ := p
    have l := (jt.sm.coordinates t).1
    have n := (jt.lg.coordinates q).2.1
    have z := jt.actual s q
    rcases h₀ with ⟨h₀,rfl⟩|⟨a₀,h₀,a₁⟩
    · obtain ⟨e₀,r⟩ := (jt.sm.root_tile s jt.src.frm.tree (jt.src.ends jt.last).1 path ed t).mp h₀
      exact side z (jt.base_copy l) l n (.inl e₀) ((jt.src.bottom b).mpr (.inl ⟨r,rfl⟩))
    rw [Encodes.eq ed] at h₀
    obtain ⟨_,_,t',c₀⟩ := h₀
    obtain ⟨rfl,rfl⟩ := pair_split (jt.sm.pos.injective jt.sm.order t t')
    rcases c₀ with ⟨ok,j₀,d₀,t₀⟩|⟨rfl,k₀,j₀,g₀,d₀,t₀⟩
    · obtain ⟨_,m⟩ := jt.win.all _ (jt.sm.coordinates t₀).2.1
      have a := Twin.forward s jt.sm jt.lg jt.win m (jt.sm.origin s t₀) a₁
      exact side z ((jt.mv.render s jt.lg).2 _ _ _ a) l n (jt.side b ok)
        ((jt.src.bottom b).mpr (.inr ⟨_,d₀,m⟩))
    obtain rfl := jt.src.single b jt.cut
    obtain ⟨_,m⟩ := jt.win.all _ (jt.sm.coordinates t₀).2.1
    have a := Twin.forward s jt.sm jt.lg jt.win m (jt.sm.origin s t₀) a₁
    exact seam z ((jt.mv.render s jt.lg).2 _ _ _ a) l g₀
      ((jt.src.bottom jt.last).mpr (.inr ⟨_,d₀,m⟩))
  refine ⟨?_,goes _⟩
  intro p₀'
  have t : ∃ w, ChildOf (Twin D g g') p₂ i w := by
    by_cases b : ∃ j, lookup p₂ i j
    · obtain ⟨j,l⟩ := b
      have m := l
      rw [Encodes.eq ed] at m
      obtain ⟨_,q⟩ := all _ (endpoints jt.sm _ _ m).2
      exact ⟨_,.inr ⟨_,l,q⟩⟩
    exact ⟨_,.inl ⟨fun j l => b ⟨_,l⟩,rfl⟩⟩
  obtain ⟨_,m⟩ := t
  rwa [p₀'.unique ht₀ (goes _ m)]
end

section
structure Repetition (M : ℕ) (ι ι' : N) (D : Class₂ A)
    (d p f l x x' u' c b g e h b' g' e' h' : Obj A) : Prop where
  src : Matches ht₀ M ι D d p f l
  win : BlockMap D x d x' u'
  mv : Motion ht₀ M ι ι' (zero A) (zero A) x' u' c
  sm : AddressMap x d c b g e h
  lg : AddressMap x' u' c b' g' e' h'

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c b g e h b' g' e' h')
include rep

theorem Repetition.actual (z : Image g' k i v) : CopyTo ht₀ M ι₀ k i v :=
  (rep.mv.render s rep.lg).2 _ _ _ (rep.lg.origin s z)

theorem Repetition.ends (p : Twin D g g' i v) :
    mem i e ∧ Le (slot A 3) v ∧ mem v (width ht₀ A M ι₁) := by
  have l := Twin.ends rep.sm rep.lg p
  refine ⟨l.1,?_,(rep.mv.render s rep.lg).1 ▸ l.2⟩
  obtain ⟨k,y,z,t,q,m⟩ := p
  have lo := (rep.src.ends m).2.1
  rcases (rep.lg.coordinates q).2.2 with rfl|w
  · obtain rfl := rep.lg.pos.domain.single q (rep.lg.initial s (rep.lg.coordinates q).2.1)
    exact lo
  rcases at_zero ((rep.lg.coordinates q).1.ord rep.lg.count) with rfl|pos
  · obtain rfl := rep.lg.pos.domain.single q (rep.lg.initial s (rep.lg.coordinates q).2.1)
    exact lo
  have r := rep.lg.before s (rep.lg.original s (rep.lg.coordinates q).2.1)
    (rep.lg.origin s q) w (.inl pos)
  exact .inl (lo.up (member_ord (rep.lg.pos.ordinal rep.lg.order) l.2) r)

theorem Repetition.new_leg (z : D i j) (w : Image h k i v) (q : Le k c) (l : mem i d) :
    ∃ t, Twin D g g' v t ∧ CopyTo ht₀ M ι₀ k j t := by
  obtain ⟨_,y⟩ := rep.lg.full q (rep.win.into z l)
  exact ⟨_,Twin.copy s rep.sm rep.lg rep.win z w y,(rep.mv.render s rep.lg).2 _ _ _ y⟩


omit s [Nonempty R] [Nonempty O] in
theorem Repetition.base_copy (l : Le k c) : CopyTo ht₀ M ι₀ k (zero A) (zero A) :=
  rep.mv.freeze (rep.src.over_base rep.win.cut) l
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c b g e h b' g' e' h')
include rep

theorem Repetition.bottom (ed : SiblingEdges p₀ g h p₂) (t : Twin D g g' i v) :
    Leg M ι₁ (zero A) v w ↔ ChildOf (Twin D g g') p₂ i w := by
  have all := Twin.all rep.sm rep.lg rep.win
  obtain ⟨k,j,z,p,q,d₀⟩ := t
  have r := rep.sm.origin s p
  have a := rep.actual s q
  obtain ⟨l,m,_⟩ := rep.lg.coordinates q
  have same (y) : lookup p₂ i y ↔ ∃ b, lookup p₀ j b ∧ Image h k b y := by
    rw [Encodes.eq ed,sibling_iff s rep.src.frm rep.sm r]
  have root : RootAt p₂ i ↔ RootAt p₀ j := by
    constructor
    · intro h b z
      obtain ⟨_,u⟩ := rep.sm.full l (rep.src.frm.tree.inside _ _ (rep.src.ends d₀).1 z)
      exact h _ ((same _).mpr ⟨_,z,u⟩)
    intro h b z
    obtain ⟨_,u,_⟩ := (same _).mp z
    exact h _ u
  have goes : ∀ y, ChildOf (Twin D g g') p₂ i y → Leg M ι₁ (zero A) v y := by
    rintro y (⟨u,rfl⟩|⟨b,g₀,d₁⟩)
    · exact rep.mv.ordinary_leg a (rep.base_copy l) l m (.inr (.inl (.inr rfl)))
        ((rep.src.bottom d₀).mpr (.inl ⟨root.mp u,rfl⟩))
    obtain ⟨_,e,t⟩ := (same _).mp g₀
    obtain ⟨_,u⟩ := rep.win.all _ ((rep.sm.eq _ _ _).mp t).2.1
    have v := Twin.forward s rep.sm rep.lg rep.win u t d₁
    exact rep.mv.ordinary_leg a ((rep.mv.render s rep.lg).2 _ _ _ v) l m (.inr (.inl (.inr rfl)))
      ((rep.src.bottom d₀).mpr (.inr ⟨_,e,u⟩))
  refine ⟨?_,goes _⟩
  intro b
  have t : ∃ w, ChildOf (Twin D g g') p₂ i w := by
    by_cases o : ∃ y, lookup p₂ i y
    · obtain ⟨_,u⟩ := o
      obtain ⟨_,_,q⟩ := (same _).mp u
      obtain ⟨_,h⟩ := all _ (rep.sm.bound s q)
      exact ⟨_,.inr ⟨_,u,h⟩⟩
    exact ⟨_,.inl ⟨fun _ m => o ⟨_,m⟩,rfl⟩⟩
  obtain ⟨_,h⟩ := t
  rwa [b.unique ht₀ (goes _ h)]
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
