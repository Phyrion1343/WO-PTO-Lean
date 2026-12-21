import OneYTruth.WeakTR.PortIssueDelta

/-! Reading addresses and sizes through an increasing inclusion. This applies both to visible columns and to an isolated suffix. -/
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


structure Columns (D : Class₂ A) (d f l e w t : Obj A) : Prop where
  single : Single D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  all : ∀ i, mem i d → ∃ v, D i v
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y → Transport Eq D x y
  kind : ∀ {i v k}, D i v → Kind t v k → Kind l i k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.columns (p : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁) :
    Columns D d f l₀ e f' l₁ :=
  ⟨p.spine.single,fun x => p.spine.ends x,p.spine.all,
    fun t x y => p.word t x y,fun t x => p.kind t x⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.columns (p : Parcel D v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁) :
    Columns D d f l₀ e f' l₁ := by
  refine ⟨p.single,fun x => p.ends x,p.all,fun t x y => p.word t x y,?_⟩
  rintro _ _ k r ⟨_,t⟩
  obtain ⟨_,_,m⟩ := src.mark (p.ends r).1
  obtain rfl := (pair_split (raw.data.single t (p.label r m))).1
  exact ⟨_,m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.pull (h : Transport Eq D w z) (t : Address z j v) :
    ∃ i, Address w j i ∧ D i v := by
  obtain ⟨a,b,k,g⟩ := t
  obtain ⟨_,_,_,p,rfl,rfl,⟨_,_,rfl,l,m⟩|⟨n,l⟩⟩ := h.spec.mp k
  · obtain rfl := (pair_split l).2
    exact ⟨_,⟨_,_,p,g⟩,m⟩
  exact (n _ l.symm).elim

variable (col : Columns D d f l₀ e f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
include col src raw

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.links (r : D i v) :
    Link f' j v z ↔ ∃ k, Link f j i k ∧ D k z := by
  obtain ⟨x,p⟩ := src.word (col.ends r).1
  obtain ⟨y,q⟩ := raw.word (col.ends r).2
  constructor
  · rintro ⟨_,t,l⟩
    obtain ⟨_,a,b⟩ := Transport.pull (col.word r p t) l
    exact ⟨_,⟨_,p,a⟩,b⟩
  rintro ⟨_,⟨_,t,l⟩,u⟩
  exact ⟨_,q,Transport.send (col.word r t q) u l⟩

omit raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.on (p : lookup f i x) : OnLetters D x := by
  intro a b k m
  obtain ⟨_,_,w⟩ := src.words.2 _ _ p
  have l : Link f b i k := ⟨_,p,_,_,m,(w.limits m).2.1,.inr rfl⟩
  exact col.all _ (src.tree.ord.1 _ (src.full.domain p) _ (src.prior _ _ _ l).2)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.size (r : D i v) : SizeAt f i a ↔ SizeAt f' v a := by
  obtain ⟨x,p⟩ := src.word (col.ends r).1
  obtain ⟨y,q⟩ := raw.word (col.ends r).2
  obtain ⟨_,_,w⟩ := src.words.2 _ _ p
  obtain ⟨_,_,z⟩ := raw.words.2 _ _ q
  have n := Transport.word (col.word r p q) w z.finite (unchanged w.finish)
    col.single (col.on src p)
  constructor
  · rintro ⟨_,k,t⟩
    obtain rfl := src.full.single p k
    obtain rfl := word_length w t
    exact ⟨_,q,n⟩
  rintro ⟨_,k,t⟩
  obtain rfl := raw.full.single q k
  obtain rfl := word_length n t
  exact ⟨_,p,w⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.may (r : D i v) (q : MayRead f' l₁ v j) : MayRead f l₀ i j := by
  rcases q with ⟨k,h⟩|⟨k,_,h,t⟩
  · exact .inl ⟨col.kind r k,(col.size src raw r).mpr h⟩
  exact .inr ⟨col.kind r k,_,(col.size src raw r).mpr h,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.can (r : D i v) (q : CanPay f' l₁ v j) : CanPay f l₀ i j :=
  q.imp (col.may src raw r) fun t => ⟨col.kind r t.1,t.2⟩

#print axioms Columns.can
#print axioms Columns.links

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
