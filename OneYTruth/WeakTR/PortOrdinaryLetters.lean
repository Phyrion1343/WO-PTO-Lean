import OneYTruth.WeakTR.PortOrdinaryStop

/-! The copied prefix is entirely real. Every remaining non-real letter comes from the original column. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay


theorem OrdinaryCopy.column (p : Image g k y v) (q : lookup W₀ v w) (r : lookup f y z) :
    ((k = zero A ∨ y ≠ x) ∧ Transport Eq (Image h k) z w) ∨
    (y = x ∧ mem (zero A) k ∧ ∃ k' m a e w' f', Register.Later k' k ∧ lookup t k m ∧
      Word (zero A) a z ∧ lookup f u f' ∧ Word (zero A) e f' ∧
      Word (zero A) e w' ∧ Transport Eq (Image h k') f' w' ∧
      Le m e ∧ Splice w' z m a w ∧ ∀ i, InPort i m → ∃ x, Address w' i x) := by
  obtain ⟨n,ny,_⟩ := pay.map.coordinates p
  rcases (assembled pay.map pay.built p).mp q with
    ⟨rfl,r₀⟩|⟨l,⟨ne,_,r₀,a⟩|⟨rfl,k',m,lt,b,_,_,_,_,r₀,r₁,c,_,a,s₀⟩⟩
  · obtain rfl := pay.src.full.single r r₀
    obtain ⟨_,_,h⟩ := pay.src.words.2 _ _ r
    refine .inl ⟨.inl rfl,unchanged_word h (pay.map.single _) ?_⟩
    intro i j y l
    exact pay.map.original s (pay.map.ord.1 _ ny _
      (pay.src.prior _ _ _ ⟨_,r,_,_,l,(h.limits l).2.1,.inr rfl⟩).2)
  · obtain rfl := pay.src.full.single r r₀
    exact .inl ⟨.inr ne,a⟩
  obtain rfl := pay.src.full.single r r₀
  have n' : Le k' _ := .inl (n.down pay.map.count lt.1)
  obtain ⟨_,_,w₀⟩ := pay.src.words.2 _ _ r₁
  obtain ⟨_,w₁,y'⟩ := pay.inp.shift s pay.map n' (.inr rfl) r₁ w₀
  obtain rfl := moved_unique a y'
  obtain ⟨_,_,b₀⟩ := (Link.address pay.src.words r₁).mp pay.hit
  have cut := (pay.lst.at_index b).2.1
  have lm := Le.down (w₀.span b₀).2 w₀.finish cut
  refine .inr ⟨rfl,l,_,_,_,_,_,_,lt,b,c,r₁,w₀,w₁,a,.inl lm,s₀,?_⟩
  intro i h
  obtain ⟨_,_,_,l⟩ := pay.src.initial s r₁ _ _ _ ⟨_,_,b₀⟩
    ⟨h.1,.inl (Le.up h.2 (Le.ord (w₀.span b₀).2 w₀.finish) cut)⟩
  obtain ⟨_,m⟩ := pay.inp.defined pay.map n' (.inr rfl) r₁ _ _ _ l.1
  exact ⟨_,Transport.send a m ⟨_,_,l⟩⟩

theorem OrdinaryCopy.letter (p : Image g k y v) (q : lookup W₀ v w) (r : lookup f y z)
    (l : AtPos w i a) (no : ∀ i, a ≠ Addr i) :
    AtPos z i a ∧ ∀ m, y = x → mem (zero A) k → lookup t k m → mem m i := by
  rcases pay.column s p q r with ⟨e,u⟩|⟨_,_,_,_,_,_,_,_,_,b,c,_,_,h,_,j,y₁,real⟩
  · obtain ⟨_,_,a⟩ := l
    obtain ⟨_,_,_,d,rfl,rfl,⟨_,_,_,e,_⟩|⟨_,rfl⟩⟩ := u.spec.mp a.1
    · exact (no _ e).elim
    refine ⟨⟨_,_,d,a.2⟩,?_⟩
    intro m eq n _
    obtain rfl := e.resolve_right (fun ne => ne eq)
    exact (SetTree.irrefl _ n).elim
  rcases (y₁.read h c j).mp l with ⟨m,w⟩|⟨m,w⟩
  · obtain ⟨_,d⟩ := real i m
    exact (no _ (h.unique w d)).elim
  refine ⟨w,?_⟩
  intro m' _ _ b'
  obtain rfl := pay.lst.2.2.2 b b'
  exact m.1

theorem OrdinaryCopy.localAt (p : Image g k y v) (l : LocalAt b f l₀ y) :
    LocalAt b W₀ l₂ v := by
  have q := pay.map.origin s p
  obtain ⟨t,⟨_,_,e,m,u⟩,a⟩ := l
  refine ⟨(pay.kind s p).mpr t,⟨_,_,(pay.sizes s q).mpr e,m,u⟩,?_⟩
  intro i w z r b
  by_cases ad : ∃ i, z = Addr i
  · exact .inl ad
  obtain ⟨_,j⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  obtain ⟨sz,w⟩ := (a i _ _ j (pay.letter s p r j b (fun _ e => ad ⟨_,e⟩)).1).resolve_left ad
  exact .inr ⟨(pay.sizes s q).mpr sz,w⟩

#print axioms OrdinaryCopy.localAt

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
