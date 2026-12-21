import OneYTruth.WeakTR.PortRightStaff

/-! Ordinary points stay nonempty. Surviving carriers and exits keep all incidence conditions. -/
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

theorem normal_copy (p : Image h k i v)
    (m : SizeAt f i a) (l : mem (zero A) a) :
    ∃ j, SizeAt W₀ v j ∧ mem (zero A) j := by
  by_cases n : i = x
  · subst i
    obtain ⟨_,a⟩ := plus s hot.ord (hot.count p)
    obtain ⟨o,_,sz,t⟩ := hot.head_height s p a
    have b₀ := a.le.down o (jt.src.owner_height hot.fire.2.2.1)
    exact ⟨_,sz,Le.down (t.2 _ b₀) (member_ord o t.1) (z_one _)⟩
  by_cases warm : Warm f l₀ r x i
  · obtain ⟨_,sz⟩ := hot.new_size s p
    have sh := hot.heated s p warm m sz
    exact ⟨_,sz,(ShiftRow.lt s (hot.count p) (.inl ⟨hot.positive,rfl⟩) sh).mpr l⟩
  exact ⟨_,(hot.cold_size s p warm n).mpr m,l⟩

theorem hot_point (n : mem v e) : Point (lookup p₂) e W₀ l₂ v := by
  obtain ⟨_,p⟩ := (hot.map.pos.onto _).mp n
  obtain ⟨_,_,rfl,_,m,_⟩ := (hot.map.tiles _).mp (hot.map.pos.domain.domain p)
  have q := hot.map.origin s p
  rcases hot.src.points _ (hot.old m) with ⟨a,_,z,t⟩|⟨a,_⟩|a|a
  · exact .inl ⟨(kind_image s hot.map hot.lab q).mpr a,normal_copy s jt hot q z t⟩
  · exact (tag₀₁ A (pair_split ((jt.src.ordinary (.inr a)).unique hot.src.data.single a)).2).elim
  · exact .inr (.inr (.inl (packet_copy s jt hot p a)))
  exact .inr (.inr (.inr (exit_copy s jt hot p a)))
#print axioms hot_point

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
