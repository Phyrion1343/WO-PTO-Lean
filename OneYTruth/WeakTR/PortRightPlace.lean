import OneYTruth.WeakTR.PortRightLowTile

/-! The position map on the tiles of an actual step is an order isomorphism. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

def PlaceAt (M : ℕ) (ι : N) (z v : Obj A) :=
  ∃ k i, z = pair k i ∧ CopyTo ht₀ M ι k i v

theorem place_low (m : ℕ) (ι : N) (z₀ : Shown B Γ p) (v₀ : Shown B Γ q) :
    Defined B Γ (fun τ => PlaceAt ht₀ m ι (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))
      (copy_def s ht₀ m ι (h1.comp (m2.ground B)) h2 (v₀.comp ((m1.trans m2).ground B)))))


omit s [Nonempty R] [Nonempty O] in
theorem place_single (M : ℕ) (ι : N) : Single (PlaceAt (A:=A) ht₀ M ι) := by
  rintro _ _ _ ⟨k,i,rfl,p⟩ ⟨k',i',e,q⟩
  obtain ⟨rfl,rfl⟩ := pair_split e
  exact copy_single ht₀ M ι k p q


variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (mv₀ : Motion ht₀ M ι₀ ι₁ a r x u c)
include mv₀


section
omit s [Nonempty R] [Nonempty O]

theorem Motion.exists_place (l : Tile x u c z) : ∃ v, PlaceAt ht₀ M ι₀ z v := by
  obtain ⟨k,i,rfl,a,b,_⟩ := l
  obtain ⟨_,rfl⟩ := (numbers _ _).mp (Le.up a (omega_ord _) mv₀.small)
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ mv₀.old _ b)
  exact ⟨_,_,_,rfl,_,_,rfl,rfl,rfl⟩

theorem Motion.lt_iff (lg : Layout x u c d g e)
    (m : mem z d) (n : mem w d) (p : PlaceAt ht₀ M ι₀ z v)
    (q : PlaceAt ht₀ M ι₀ w t) : Precedes z w ↔ mem v t := by
  constructor
  · obtain ⟨_,_,rfl,b⟩ := p
    obtain ⟨_,_,rfl,h⟩ := q
    exact mv₀.preserves ((lg.tiles _).mp m) ((lg.tiles _).mp n) b h
  intro l
  rcases lg.order.cmp _ _ m n with b|b|b
  · exact b
  · subst w
    rw [place_single ht₀ M ι₀ p q] at l
    exact (SetTree.irrefl _ l).elim
  obtain ⟨_,_,rfl,p⟩ := p
  obtain ⟨_,_,rfl,q⟩ := q
  have r := mv₀.preserves ((lg.tiles _).mp n) ((lg.tiles _).mp m) q p b
  exact (SetTree.irrefl _ ((numeral_ord _ _).2 _ (mv₀.target ((lg.tiles _).mp m) p) _ r _ l)).elim
end
#print axioms Motion.lt_iff

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
