import OneYTruth.WeakTR.PortLive

/-! Old-name intervals under ordinary copying and substitution of a suffix. In a retained interval the previous boundary is either preserved or replaced by a real internal address. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.crop (p : Live g x r m k) (o : IsOrd k)
    (q : Le m m') (v : Le k' k) (h : mem m' k')
    (a₀ : ∀ i, Span m' k' i → ∀ y, AtPos g' i y ↔ AtPos g i y)
    (c : (∃ y, Address g' m' y) ∧ (m' = tag₁ A ∨ ¬Address g' m' x)) :
    Live g' x r m' k' :=
  ⟨q.down (member_ord (v.ord o) h) p.1,
    fun _ h y => (a₀ _ h y).trans (p.2.1 _ (between o q v h) y),c⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.left_cover (p : Live g x r m k) (o : IsOrd k)
    (v : Le k' k) (h : mem m' k') (q : Hi m c m')
    (a₀ : ∀ i, Span c k' i → ∀ y, AtPos g' i y ↔ AtPos g i y)
    (new₀ : mem (zero A) c → (∃ y, Address g' c y) ∧ ¬Address g' c x) :
    Live g' x r m' k' := by
  refine p.crop o q.1 v h (fun i l => a₀ _ (between (v.ord o) q.2.1 (.inr rfl) l)) ?_
  have n := member_ord (v.ord o) h
  rcases q.2.1 with t|t
  · have e := q.2.2.resolve_right (fun y => SetTree.irrefl _ (y ▸ t))
    subst m
    obtain ⟨y,r₀⟩ := p.2.2.1
    have b := a₀ m' ⟨t,.inl h⟩
    exact ⟨⟨_,(b _).mpr r₀⟩,p.2.2.2.imp id (fun k a => k ((b _).mp a))⟩
  subst c
  have f := new₀ (q.1.down n p.1)
  exact ⟨f.1,.inr f.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.splice (p : Live g x r m k) (u : Word (zero A) a f)
    (w : Word (zero A) b g) (v : Le k b)
    (t : Splice f g c b g') (n : Le c a)
    (h : mem m' k) (q : Hi m c m')
    (z : mem (zero A) c → ∃ y, Address f c y ∧ y ≠ x) :
    Live g' x r m' k := by
  refine p.left_cover (v.ord w.finish) (.inr rfl) h q
    (fun i p _ => t.high u w n ⟨p.1,p.2.chain v w.finish⟩) ?_
  intro l
  obtain ⟨y,b₀,e⟩ := z l
  exact ⟨⟨_,(t.low u w n ⟨l,.inr rfl⟩).mpr b₀⟩,
    fun p => e (Address.unique u b₀ ((t.low u w n ⟨l,.inr rfl⟩).mp p))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Live.plug (p : Live g x r m k) (u : Word (zero A) c f)
    (w : Word (zero A) b g) (v : Le k b) (q₀ : Word e d h)
    (t : Plug f h g c e g') (n : Le e k)
    (l : mem m' e) (q : Hi m c m')
    (z : mem (zero A) c → ∃ y, Address f c y ∧ y ≠ x) :
    Live g' x r m' e := by
  have n₀ := n.chain v w.finish
  refine p.left_cover (v.ord w.finish) n l q
    (fun i p _ => t.absolute u q₀ w n₀ p) ?_
  intro i
  obtain ⟨y,b₀,e'⟩ := z i
  have m₀ := q.2.1.chain (.inl l) (n₀.ord w.finish)
  have r₀ (x) : Address g' c x ↔ Address f c x :=
    exists_congr fun _ => exists_congr fun _ => t.front_segment w q₀ n₀ m₀ (.inr rfl)
  exact ⟨⟨_,(r₀ _).mpr b₀⟩,fun p => e' (Address.unique u b₀ ((r₀ _).mp p))⟩

#print axioms Live.splice
#print axioms Live.plug
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
