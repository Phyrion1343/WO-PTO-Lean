import OneYTruth.WeakTR.PortRightHeadRead

/-! The owner paths and childless exits are preserved on every tile of a heat step. -/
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

theorem exit_copy (p : Image g k i v) (tip : Exit (lookup p₀) d f l₀ i) :
    Exit (lookup p₂) e W₀ l₂ v := by
  have hit := hot.fire.payment hot.src
  have src := hot.src
  obtain ⟨_,lst,_⟩ := tight_list s src hit (jt.rising hot).fin hot.map.copies
  have input := src.input hit lst
  obtain ⟨n,t,leaf,m,y,q,c₀⟩ := tip
  obtain ⟨w,w₀,t'⟩ := input.carry_exit s hot.map hot.lab src.tree src.path src.data.single
    hot.fire.root.1 p n q
  have a := hot.map.origin s p
  have ne := hot.fire.root.1.off_exit src.data.single n
  have off := Warm.no_exit (f:=f) (x:=x) (c:=r) src n
  rw [Encodes.eq hot.ed]
  exact ⟨(kind_image s hot.map hot.lab a).mpr n,(mark_image s hot.map hot.lab a).mpr t,
    copied_leaf hot.map p leaf src.tree.ord hot.fire.1.1.1,
    (hot.cold_size s a off ne).mpr m,_,t',
    (hot.mirror s a off ne).owned (hot.map.single _) c₀ (hot.map.origin s w₀)⟩

theorem image_belongs (p : Image g k i v) (m : Belongs (lookup p₀) l₀ i y) :
    ∃ w, Image g k y w ∧ Belongs (lookup p₂) l₂ v w := by
  rw [Encodes.eq hot.ed]
  have src := hot.src
  obtain ⟨_,lst,_⟩ := tight_list s src (hot.fire.payment src) (jt.rising hot).fin hot.map.copies
  have input := src.input (hot.fire.payment src) lst
  exact input.carry_chip s hot.map hot.lab src.tree src.path src.data.single hot.fire.root.1 p m
#print axioms exit_copy

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
