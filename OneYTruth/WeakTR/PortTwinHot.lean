import OneYTruth.WeakTR.PortTwinRaise

/-! All three types of copied columns agree after heating, with the same segment boundaries. -/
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
variable (limit₀ : mem u d) (limit₀' : mem u' d')
    (inj : ∀ i j v, D i v → D j v → i = j)
include limit₀ limit₀' inj

theorem Twin.hot_column (q : Le k a) (p : D i j) (m : mem i u)
    (l : HotColumn f l₀ c h x k i y) (r : HotColumn f' l₁ c h' x' k j z) :
    Transport Eq (Twin D g g') y z := by
  rcases l with ⟨e,l⟩|⟨b,l⟩ <;> rcases r with ⟨e',r⟩|⟨b',r⟩
  · exact Twin.old_word s sm lg win src col (.inl limit₀) (.inl m) p l r
  · exact (SetTree.irrefl _ (e ▸ b')).elim
  · exact (SetTree.irrefl _ (e' ▸ b)).elim
  rcases l with ⟨i₀,l⟩|⟨i₀,_,w,l⟩ <;> rcases r with ⟨j₀,r⟩|⟨j₀,_,w',r⟩
  · exact Twin.hot_seam s sm lg win q l r
  · subst i
    exact (j₀ (win.single p win.cut)).elim
  · subst j
    exact (i₀ (inj _ _ _ p win.cut)).elim
  have eq := col.warm s src raw win.low inj (c:=c) p win.cut
  rcases l with ⟨u,l⟩|⟨u,l⟩ <;> rcases r with ⟨v,r⟩|⟨v,r⟩
  · exact Twin.raise_word s sm lg win src raw col limit₀ limit₀' q p m w w' l r
  · exact (v (eq.mp u)).elim
  · exact (u (eq.mpr v)).elim
  exact Twin.shift s sm lg win src raw col (.inl limit₀) (.inl limit₀') q
    (.inl m) (.inl (win.into p m)) p w w' l r

theorem Twin.hot (l : HotWords f l₀ c g h x e W₀) (r : HotWords f' l₁ c g' h' x' e' W₁)
    (a₀ : Twin D g g' v w) (m : lookup W₀ v y) (n : lookup W₁ w z) :
    Transport Eq (Twin D g g') y z := by
  obtain ⟨_,_,_,p,q,t⟩ := a₀
  have h := sm.coordinates p
  exact Twin.hot_column s sm lg win src raw col limit₀ limit₀' inj h.1 t h.2.1
    ((l.get sm p).mp m) ((r.get lg q).mp n)

#print axioms Twin.hot

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
