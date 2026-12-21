import OneYTruth.WeakTR.PortTwinMap

/-! If the original larger graph has a separate prefix, each of the three layout operations retains exactly that prefix. -/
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

variable (before₀ : Le r x') (past : ∀ i j, D i j → ¬mem j r)
    (cover₀ : ∀ j, mem j u' → mem j r ∨ ∃ i, mem i u ∧ D i j)
include before₀ past cover₀

omit past cover₀ sm win [Nonempty R] in
theorem Twin.prefix (m : mem j r) : lookup g' (pair (zero A) j) j :=
  lg.initial s (lg.ord.1 _ lg.first _ (before₀.down (member_ord lg.ord lg.first) m))

omit cover₀ sm win [Nonempty R] in
theorem Twin.lower (p : Twin D g g' v w) : ¬ mem w r := by
  obtain ⟨k,i,j,t,q,y⟩ := p
  intro m
  have n := lg.ord.1 _ lg.first _ (before₀.down (member_ord lg.ord lg.first) m)
  obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order q (lg.initial s n))
  exact past _ _ y m

omit past [Nonempty R] in
theorem Twin.cover (m : mem w e') : mem w r ∨ ∃ v, Twin D g g' v w := by
  obtain ⟨_,q⟩ := (lg.pos.onto _).mp m
  obtain ⟨k,j,rfl,n,h,l⟩ := (lg.tiles _).mp (lg.pos.domain.domain q)
  rcases cover₀ j h with p|⟨i,b,t⟩
  · have z := l.resolve_right (fun a => opposite (member_ord lg.ord h) a
      (before₀.down (member_ord lg.ord lg.first) p))
    subst k
    exact .inl (lg.pos.domain.single (lg.initial s h) q ▸ p)
  obtain ⟨_,v,_⟩ := sm.total n b (l.imp_right (win.le sm t b).mpr)
  exact .inr ⟨_,_,_,_,v,q,t⟩

theorem Twin.suffix : Suffix (Twin D g g') r e e' := by
  exact ⟨twin_low s win.low _ _,Twin.single sm lg win,fun a => Twin.ends sm lg a,
    Twin.all sm lg win,fun b => Twin.lower s lg before₀ past b,
    fun _ m => Twin.cover s sm lg win before₀ cover₀ m,fun a b => Twin.lt sm lg win a b⟩

omit past cover₀ win sm [Nonempty R] in
theorem Twin.limit : Le r e' := by
  have l := (lg.pos.onto x').mpr ⟨_,lg.initial s lg.first⟩
  exact .inl (before₀.up (member_ord (omega_ord _) lg.size) l)

#print axioms Twin.suffix

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
