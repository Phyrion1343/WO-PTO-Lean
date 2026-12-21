import OneYTruth.WeakTR.PortInsertion

/-! An installed carrier always retains its own parent in the template. Only a root can inherit an old bottom edge. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

omit [Nonempty N] [Nonempty R] in
theorem Insertion.foreign_parent (p : Offset g i v) (q : lookup p₂ v y)
    (chip : Chip l₂ v ∨ Kind l₂ v (exitT A)) :
    ∃ j, lookup p₄ i j ∧ Offset g j y := by
  have t := ins.tpl.2.2.1
  have n := (ins.sc.bound p).1
  refine ((ins.parent s p).mp q).resolve_left ?_
  rintro ⟨root,_⟩
  rcases chip with k|k
  · have k₀ : Chip l₄ i := k.imp (ins.kind s p).mpr (ins.kind s p).mpr
    obtain ⟨_,_,⟨_,e,_⟩|⟨_,_,e,_⟩,_⟩ := t.chip n k₀
    · exact root _ e
    exact root _ e
  obtain ⟨_,_,_,_,_,⟨_,e,_⟩,_⟩ := t.exitT n ((ins.kind s p).mpr k)
  exact root _ e

omit [Nonempty N] [Nonempty R] in
theorem Insertion.off_old (n : mem y u) (q : lookup p₂ v y)
    (chip : Chip l₂ v ∨ Kind l₂ v (exitT A)) : mem v u := by
  rw [Encodes.eq ins.ed] at q
  rcases q with ⟨h,_⟩|⟨_,p,h⟩
  · exact h
  have a : lookup p₂ v y := (ins.parent s p).mpr h
  obtain ⟨_,_,r⟩ := ins.foreign_parent s p a chip
  exact ((offset_suffix s ins.sc).lower r n).elim

omit [Nonempty N] [Nonempty R] in
theorem Insertion.real_input (p : Offset g i v) (t : Link W₀ j v x)
    (n : mem x u) : Link f j u x ∧ Le j m := by
  obtain ⟨_,a,b⟩ := t
  obtain ⟨_,_,r⟩ := ins.bind s p a
  have stop {w z} (p : Transport Eq (Offset g) w z) (q : Address z j x) : False := by
    obtain ⟨_,_,l⟩ := Transport.pull p q
    exact (offset_suffix s ins.sc).lower l n
  rcases r with ⟨_,h⟩|⟨_,_,_,_,w,q,k⟩
  · exact (stop h b).elim
  obtain ⟨_,l,m⟩ := ins.size
  rcases (k.read l m).mp b with (e|⟨z,v⟩)|e
  · exact (stop q e).elim
  · exact ⟨⟨_,ins.look,v⟩,z.2⟩
  obtain ⟨_,_,v⟩ := w.2.2.1
  exact (v.no_addr e).elim

#print axioms Insertion.real_input
#print axioms Insertion.off_old

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
