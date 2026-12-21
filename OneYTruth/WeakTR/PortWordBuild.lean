import OneYTruth.WeakTR.PortColumn

/-! Construct each column of the actual list, including a seam with empty right part when the payee is an N point of height J. -/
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

/-- Data before any copy is installed. The only capacity needed for
the seam itself is that its predecessor lies in the payee's word. -/
structure Input (f d x u j a t : Obj A) : Prop where
  words : HasWords f d
  all : ∀ i, mem i u → ∃ w, lookup f i w
  prior : Earlier f d
  chains : Chains f
  pay : Link f j u x
  fits : ∀ w b, lookup f x w → Word (zero A) b w → ∀ m, mem m j → Le m b
  cuts : ListAt f u x j a t

variable (p₀' : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
include p₀' r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Input.defined (n : Le k a) (l : Le i u) (m : lookup f i w) :
    OnLetters (Image h k) w := by
  intro a b y v
  obtain ⟨_,_,q⟩ := p₀'.words.2 _ _ m
  have z : Link f b i y := ⟨_,m,_,_,v,(q.limits v).2.1,.inr rfl⟩
  exact r₀.full n (l.down r₀.ord (p₀'.prior _ _ _ z).2)

theorem Input.shift (n : Le k a) (l : Le i u) (m : lookup f i w)
    (q : Word (zero A) c w) :
    ∃ z, Word (zero A) c z ∧ Transport Eq (Image h k) w z := by
  have y := unchanged q.finish
  obtain ⟨z,v,t⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    (image_low s h k) y.single (r₀.single _) q
  exact ⟨_,t.word q v y (r₀.single _) (p₀'.defined r₀ n l m),t⟩

theorem Input.build (n : Le k a) (l : mem i u) (m : lookup f i w)
    (q : Word (zero A) c w) :
    ∃ z, Word (zero A) c z ∧ Column f h t x u k i z := by
  rcases at_zero (n.ord r₀.count) with rfl|p
  · exact ⟨_,q,.inl ⟨rfl,m⟩⟩
  by_cases eq : i = x
  · subst i
    obtain ⟨k',v⟩ := precedes (n.up (omega_ord _) r₀.copies) p
    obtain ⟨b',r⟩ := p₀'.cuts.2.2.1 _ ⟨p,n⟩
    have b₀ := (p₀'.cuts.at_index r).2.1
    obtain ⟨y,u₀,_,_,h₀⟩ := p₀'.pay
    obtain ⟨_,b,w₀⟩ := p₀'.words.2 _ _ u₀
    obtain ⟨_,v₀,a₀⟩ := p₀'.shift s r₀ (.inl (n.down r₀.count v.1)) (.inr rfl) u₀ w₀
    have fit := p₀'.fits _ _ m q _ b₀
    obtain ⟨_,y₀,e⟩ := splice s v₀ q (.inl ((w₀.span h₀).2.down w₀.finish b₀)) fit
    exact ⟨_,y₀,.inr ⟨p,.inr ⟨rfl,_,_,v,r,_,_,_,_,m,u₀,q,fit,a₀,e⟩⟩⟩
  obtain ⟨_,v,h⟩ := p₀'.shift s r₀ n (.inl l) m q
  exact ⟨_,v,.inr ⟨p,.inl ⟨eq,_,m,h⟩⟩⟩

theorem Input.column (n : Le k a) (l : mem i u) :
    ∃ z, Column f h t x u k i z := by
  obtain ⟨_,v⟩ := p₀'.all _ l
  obtain ⟨_,_,q⟩ := p₀'.words.2 _ _ v
  obtain ⟨_,_,z⟩ := p₀'.build s r₀ n l v q
  exact ⟨_,z⟩

#print axioms Input.build
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
