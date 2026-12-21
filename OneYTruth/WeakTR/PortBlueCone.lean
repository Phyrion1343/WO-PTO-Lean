import OneYTruth.WeakTR.PortLocalCone

/-! §4.3. The endpoint colors are red followed by blue. No analogous monochromatic assertion is made for red cones. -/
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

variable {homes reds homes' reds' tickets tickets' : Obj A}

variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)

include src rows

/-- A red higher endpoint forces every lower high endpoint to be red. -/
theorem LocalRows.downward_red (n : mem y d)
    (lower : Peak f i y x) (upper : Peak f j y z)
    (hi : mem b i) (lt : Le i j) (red : mem z reds) : mem x reds := by
  rcases lt with l|rfl
  · obtain ⟨_,_,w⟩ := rows.2.1 _ (rows.1 _ red)
    obtain ⟨_,_,p,t⟩ := show HeightAt f z j from upper.2
    have pos := Le.up (at_zero (member_ord lower.2.1 hi)).symm lower.2.1 hi
    have c := SizeAt.place p ⟨pos,t.2 _ l⟩
    obtain ⟨v,k,_,r⟩ := w.2 _ hi c
    have e : Peak f i y v := ⟨(trace_down s src upper.1 n pos (.inl l)).trans k.1,k.2⟩
    exact (e.unique s src n lower) ▸ r red
  exact (upper.unique s src n lower) ▸ red

def Blue (homes reds i : Obj A) := mem i homes ∧ ¬mem i reds

theorem LocalRows.blue_cone (r : Blue homes reds x) (h : HeightAt f x c)
    (n : mem y d) (q : Cone f l₀ c x y) :
    Blue homes reds y ∧
    ∀ j, Le c j → HasPlace f j y → ∃ w, Peak f j y w ∧ Blue homes reds w := by
  have local₀ := (rows.at_heat s src n q h).mpr r.1
  have hi := (rows.2.1 _ r.1).2.1.tall src.words h
  have u : Peak f c y x := ⟨q.2,h⟩
  refine ⟨⟨local₀,fun p => r.2 (rows.red_end s src p u hi)⟩,?_⟩
  intro j t m
  obtain ⟨w,peak,inside,_⟩ := (rows.2.1 _ local₀).2.2.2 j
    (t.down (by
      obtain ⟨_,_,z,_,_,e⟩ := m
      obtain ⟨_,_,v⟩ := src.words.2 _ _ z
      exact (v.span e).2.ord v.finish) hi) m
  exact ⟨_,peak,inside,fun red => r.2 (rows.downward_red s src n u peak hi t red)⟩

#print axioms LocalRows.blue_cone

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
