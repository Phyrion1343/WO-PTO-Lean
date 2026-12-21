import OneYTruth.WeakTR.PortRenamedSeams

/-! Matching different seam cut positions for every copy of a real payment. -/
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

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col
variable (end₀ : D u u') (limit₀ : mem u d) (limit₀' : mem u' d')
include end₀ limit₀ limit₀'

omit [Nonempty R] in
theorem Twin.seam (q : Le k a) (p : SeamWord f h x u k m y)
    (r : SeamWord f' h' x' u' k m y') : Transport Eq (Twin D g g') y y' := by
  obtain ⟨_,_,_,_,c,t,w,_,r₁,l⟩ := p
  obtain ⟨_,_,_,_,c',t',w',_,r₂,l'⟩ := r
  have h₀ := (col.size src raw win.cut).mp ⟨_,c,w⟩
  obtain ⟨_,g₀,v⟩ := h₀
  obtain rfl := raw.full.single c' g₀
  obtain rfl := word_length w' v
  exact Transport.splice (Twin.shift s sm lg win src raw col (.inl limit₀) (.inl limit₀') q
    (.inr rfl) (.inr rfl) end₀ t t' r₁ r₂)
    (Twin.old_word s sm lg win src col (.inl limit₀) (.inl sm.first) win.cut c c') l l'

omit [Nonempty R] in
theorem Twin.column (q : Le k a) (p : D i j) (m : mem i u)
    (r : Single (lookup t)) (z₀' : Column f h t x u k i y)
    (z₁' : Column f' h' t x' u' k j y') : Transport Eq (Twin D g g') y y' := by
  rcases z₀' with ⟨e,l⟩|⟨b,l⟩ <;> rcases z₁' with ⟨e',l'⟩|⟨b',l'⟩
  · exact Twin.old_word s sm lg win src col (.inl limit₀) (.inl m) p l l'
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases l with ⟨e,_,w,y⟩|⟨e,_,_,w,c,v⟩ <;> rcases l' with ⟨a,_,t,z⟩|⟨a,_,_,t,h,d⟩
  · exact Twin.shift s sm lg win src raw col (.inl limit₀) (.inl limit₀') q
      (.inl m) (.inl (win.into p m)) p w t y z
  · subst j
    exact (e (win.injective sm p win.cut m sm.first)).elim
  · subst i
    exact (a (win.single p win.cut)).elim
  obtain rfl := before_eq w t
  obtain rfl := r c h
  exact Twin.seam s sm lg win src raw col end₀ limit₀ limit₀' (.inl (q.down sm.count w.1)) v d

omit [Nonempty R] in
theorem Twin.built (r : Single (lookup t)) (l : Builds f g h t x u e W₀)
    (b : Builds f' g' h' t x' u' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (q : lookup W₁ w z) :
    Transport Eq (Twin D g g') y z := by
  obtain ⟨_,_,_,p,q',t⟩ := a₀
  have h := sm.coordinates p
  exact Twin.column s sm lg win src raw col end₀ limit₀ limit₀' h.1 t h.2.1 r
    ((assembled sm l p).mp m) ((assembled lg b q').mp q)

#print axioms Twin.built

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
