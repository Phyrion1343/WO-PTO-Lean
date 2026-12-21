import OneYTruth.WeakTR.PortRehang

/-! Non-root words of the entire good tail, including any previously issued subwork, are copied from their full records. -/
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

variable {t' : Obj A}

variable (p₀' : Rehang u a a' b b' g g' e e' h h')
    (data₀ : Input f d (zero A) u j a t) (data₁ : Input f d (zero A) u j a' t')
    (z₀ : Exact (ValueAt f g h t (zero A) u) e W₀)
    (z₁ : Exact (ValueAt f g' h' t' (zero A) u) e' W₁)
    (del : Tail t t')
include p₀' data₀ data₁ z₀ z₁

theorem Rehang.ordinary (l : Register.Later k k') (i₀ : i ≠ zero A)
    (p : lookup g' (pair k i) y) (q : lookup g (pair k' i) z)
    (v₀ : lookup W₀ z w) (v₁ : lookup W₁ y v) :
    Transport Eq (Hang g g') v w := by
  have r := p₀'.large
  have r' := p₀'.small
  obtain ⟨n,m,_⟩ := r.coordinates q
  obtain ⟨_,_,a,c,h⟩ := data₀.copied s r z₀ n m i₀ (r.origin s q)
  obtain ⟨_,_,a',c',h'⟩ := data₁.copied s r' z₁ (r'.coordinates p).1 m i₀ (r'.origin s p)
  obtain rfl := data₀.words.1 _ _ _ a a'
  obtain rfl := (data₀.hasWords s r z₀).1 _ _ _ c v₀
  obtain rfl := (data₁.hasWords s r' z₁).1 _ _ _ c' v₁
  exact Forest.via (p₀'.via l n) (r'.single _) p₀'.single h' h (data₀.defined r n (.inl m) a)

omit data₁ z₀ z₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.root_word (m : lookup f (zero A) w) :
    Transport Eq (Hang g g') w w := by
  obtain ⟨_,_,q⟩ := data₀.words.2 _ _ m
  apply unchanged_word q p₀'.single
  intro a b x h₀
  exact (SetTree.zero _ _ (data₀.prior _ _ _ ⟨_,m,_,_,h₀,(q.limits h₀).2.1,.inr rfl⟩).2).elim

omit data₁ z₀ z₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.seam (l : Register.Later k k') (n : Le k' a)
    (p : SeamWord f h (zero A) u k' m w) (q : SeamWord f h' (zero A) u k m v) :
    Transport Eq (Hang g g') v w := by
  obtain ⟨_,_,_,_,a₀,b₀,c₀,_,x₀,y₀⟩ := p
  obtain ⟨_,_,_,_,a₁,b₁,c₁,_,x₁,y₁⟩ := q
  obtain rfl := data₀.words.1 _ _ _ a₀ a₁
  obtain rfl := data₀.words.1 _ _ _ b₀ b₁
  obtain rfl := word_length c₀ c₁
  have p := Forest.via (p₀'.via l n) (p₀'.small.single _) p₀'.single x₁ x₀
    (data₀.defined p₀'.large n (.inr rfl) b₀)
  exact relabel_splice p (p₀'.root_word data₀ a₀) y₁ y₀

#print axioms Rehang.ordinary
#print axioms Rehang.seam
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
