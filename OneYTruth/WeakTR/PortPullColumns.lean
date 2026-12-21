import OneYTruth.WeakTR.PortTwinPay

/-! Reading the local tables of a subforest, allowing an external parent below all its roots. -/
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


structure Pull (D : Class₂ A) (d p f l e q w t : Obj A) : Prop where
  low : WRel D
  single : Single D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  all : ∀ i, mem i d → ∃ v, D i v
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)
  up : ∀ {i j v w}, D i v → D j w → lookup p i j → lookup q v w
  down : ∀ {i j v w r}, D i v → D j w → lookup q v r → Le w r →
    ∃ k, lookup p i k ∧ D k r
  label : ∀ {i v z}, D i v → lookup l i z → lookup t v z
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y → Transport Eq D x y
  addr : ∀ {i x}, lookup f i x → OnLetters D x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Separate.pull (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (letters : ∀ i x, lookup f i x → OnLetters D x) :
    Pull D d p₀ f l₀ e p₁ f' l₁ :=
  ⟨sep.spine.low,sep.spine.single,fun t => sep.spine.ends t,sep.spine.all,
    fun t q => sep.spine.lt t q,fun t q r => (sep.spine.parent t).mpr ⟨_,r,q⟩,
    fun t _ r _ => (sep.spine.parent t).mp r,fun t q => sep.label t q,
    fun t q r => sep.word t q r,fun t => letters _ _ t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Parcel.pull (par : Parcel D u d p₀ f l₀ e p₁ f' l₁)
    (before : ∀ i v, D i v → ¬Le v u)
    (letters : ∀ i x, lookup f i x → OnLetters D x) :
    Pull D d p₀ f l₀ e p₁ f' l₁ := by
  refine ⟨par.low,par.single,fun t => par.ends t,par.all,fun t q => par.lt t q,
    fun t q r => (par.parent t).mpr (.inr ⟨_,r,q⟩),?_,fun t q => par.label t q,
    fun t q r => par.word t q r,fun t => letters _ _ t⟩
  intro i j v w r t q h l
  rcases (par.parent t).mp h with ⟨_,rfl⟩|k
  · exact (before _ _ q l).elim
  exact k

variable (src : Tables d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (p₅ : Pull D d p₀ f l₀ e p₁ f' l₁)
include src raw p₅

omit raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.inj (t : D i v) (r : D j v) : i = j := by
  rcases SetTree.Build.compare _ _ (member_ord src.tree.ord (p₅.ends t).1)
    (member_ord src.tree.ord (p₅.ends r).1) with h|h|h
  · exact (SetTree.irrefl _ ((p₅.lt t r).mp h)).elim
  · exact h
  exact (SetTree.irrefl _ ((p₅.lt r t).mp h)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.label_back (t : D i v) (h : lookup l₁ v z) : lookup l₀ i z := by
  obtain ⟨_,q⟩ := (src.data.2 _ (p₅.ends t).1).exists
  exact raw.data.single (p₅.label t q) h ▸ q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.columns : Columns D d f l₀ e f' l₁ :=
  ⟨p₅.single,fun r => p₅.ends r,p₅.all,fun r p q => p₅.word r p q,
    fun r ⟨_,h⟩ => ⟨_,p₅.label_back src raw r h⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.links (r : D i v) :
    Link f' j v z ↔ ∃ k, Link f j i k ∧ D k z := by
  obtain ⟨_,m⟩ := (src.full.2 _ (p₅.ends r).1).exists
  obtain ⟨_,n⟩ := raw.word (p₅.ends r).2
  constructor
  · rintro ⟨_,q,t⟩
    obtain ⟨_,h,a⟩ := Transport.pull (p₅.word r m q) t
    exact ⟨_,⟨_,m,h⟩,a⟩
  rintro ⟨_,⟨_,q,t⟩,a⟩
  exact ⟨_,n,Transport.send (p₅.word r q n) a t⟩

omit raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.size (r : D i v) (h : SizeAt f' v c) : SizeAt f i c := by
  obtain ⟨_,m⟩ := (src.full.2 _ (p₅.ends r).1).exists
  obtain ⟨_,_,w⟩ := src.words.2 _ _ m
  obtain ⟨_,n,z⟩ := h
  have q := (p₅.word r m n).word w z.finite (unchanged w.finish) p₅.single (p₅.addr m)
  obtain rfl := word_length z q
  exact ⟨_,m,w⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pull.sent (l : Link f j i x) : ∃ v w, D i v ∧ D x w ∧ Link f' j v w := by
  have a := l
  obtain ⟨_,m,_,_,h,_⟩ := a
  obtain ⟨_,t⟩ := p₅.all _ (src.full.domain m)
  obtain ⟨_,r⟩ := p₅.addr m _ _ _ h
  exact ⟨_,_,t,r,(p₅.links src raw t).mpr ⟨_,l,r⟩⟩

#print axioms Pull.sent

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
