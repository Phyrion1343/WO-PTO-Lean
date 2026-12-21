import OneYTruth.WeakTR.PortRightCarry

/-! The word length of each chip stays equal to its own owner's height. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem packet_copy (p : Image g k i v) (m : Packet (lookup p₀) f l₀ i) :
    Packet (lookup p₂) W₀ l₂ v := by
  obtain ⟨y,a,p₀',⟨o,j,sz,t⟩,m,own⟩ := m
  obtain ⟨w,w₀,b₀⟩ := image_belongs s jt hot p p₀'
  have z := hot.map.origin s p
  have z' := hot.map.origin s w₀
  have ne := hot.fire.root.1.off_chip hot.src.data.single p₀'.chip
  have eq := Warm.chip_iff s hot.src hot.fire (hot.member z) p₀'
  by_cases l : Warm f l₀ r x i
  · obtain ⟨a',b⟩ := hot.new_size s z
    have y₀ := hot.heated s z l m b
    refine ⟨_,_,b₀,?_,b,?_⟩
    · by_cases ux : y = x
      · subst y
        obtain rfl := (show HeightAt f x a from ⟨o,_,sz,t⟩).unique hot.src.words hot.fire.2.2.1
        obtain ⟨_,q⟩ := plus s hot.ord (hot.count z)
        obtain rfl := ShiftRow.single s (hot.count z) y₀ (ShiftRow.up s q hot.ord)
        exact hot.head_height s z' q
      obtain ⟨_,b'⟩ := hot.new_size s z'
      have q : Warm f l₀ r x y := .inl ⟨eq.mp l,ux⟩
      have a₀ := hot.heated s z' q sz b'
      have le := Warm.height s hot.src hot.fire (hot.member z') q sz
      exact ⟨y₀.ord o,_,b',a₀.next s (hot.count z) y₀ t (Le.up le.2 o t.1) hot.ord⟩
    intro j' w'
    by_cases oj : IsOrd j'
    · obtain ⟨i',e⟩ := Slide.total s hot.ord (hot.count z) hot.positive oj
      rw [hot.raise_link s z l e,e.in_port s (hot.count z) hot.positive y₀]
      constructor
      · rintro ⟨_,u,v⟩
        obtain ⟨v₀,rfl⟩ := (own _ _).mp u
        exact ⟨v₀,hot.map.single _ v z'⟩
      rintro ⟨v₀,rfl⟩
      exact ⟨_,(own _ _).mpr ⟨v₀,rfl⟩,z'⟩
    exact iff_of_false (fun q => oj (q.pos hot.tab.words).2) (fun q => oj (Le.ord q.1.2 (y₀.ord o)))
  have off : ¬Cone f l₀ r x y := mt eq.mpr l
  exact ⟨_,_,b₀,⟨o,_,(hot.off_size s z' (.inl p₀'.owner) off).mpr sz,t⟩,
    (hot.cold_size s z l ne).mpr m,(hot.mirror s z l ne).owned (hot.map.single _) own z'⟩
#print axioms packet_copy

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
