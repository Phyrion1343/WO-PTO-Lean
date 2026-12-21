import OneYTruth.WeakTR.PortExposure

/-! The visible parent map keeps the original bottom edges and the last G mark. -/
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

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀) (tr₀ : Three bound m w' g' p₁ f' l₁)
    (show₀ : Exposure A k₀ v)
include cfg tr₀ show₀

omit [Nonempty N] [Nonempty R] in
theorem Exposure.spine : Spine (lookup v) (slot A 3) p₁ (slot A (tailSize k₀)) p₀ := by
  refine ⟨fun i y => Defined.arithmetic s ((Expr.const _ v).entry i y),show₀.unique,
    fun p => show₀.limits p,fun _ m => (show₀.total.2 _ m).exists,
    fun p q => show₀.order p q,?_⟩
  intro i y z p
  obtain ⟨j,_,n,rfl,rfl⟩ := show₀.read.mp p
  by_cases e : j = 0
  · subst j
    have no := (cfg.parent.preorder s).empty (cfg.words.total.domain cfg.root)
    have no' := (tr₀.parent.preorder s).empty (tr₀.words.total.domain tr₀.columns.root)
    exact iff_of_false (no _) (fun ⟨_,q,_⟩ => no' _ q)
  have u := tr₀.parent.get (show 1 ≤ j by omega) n
  have r := cfg.parent.get (show 1 ≤ 3*k₀+j by omega) (by unfold tailSize; omega)
  rw [exposeAt,if_neg e]
  have t : lookup v (parent A j) (parent A (3*k₀+j)) := by
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · rw [parent,if_pos (by decide),parent,if_pos (by omega)]
      exact show₀.at_root
    rw [parent,if_neg (by decide),parent,if_neg (by omega),
      show 3*k₀+2-1 = 3*k₀+1 by omega]
    exact show₀.get (j:=1) (by decide) (by decide)
  constructor
  · intro h
    obtain rfl := cfg.parent.unique r h
    exact ⟨_,u,t⟩
  rintro ⟨_,q,k⟩
  obtain rfl := tr₀.parent.unique u q
  obtain rfl := show₀.unique t k
  exact r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exposure.labels (h : lookup v i y) (q : MarkAt l₀ y a) : MarkAt l₁ i a := by
  obtain ⟨j,_,n,rfl,rfl⟩ := show₀.read.mp h
  obtain ⟨_,p⟩ := q
  let k := if j = 0 then 0 else 3*k₀+j
  have l : k < tailSize k₀ := by unfold k tailSize; split <;> omega
  have e := (pair_split (cfg.marks.unique p (cfg.marks.get (Nat.zero_le _) l))).2
  have eq : k = lastG k₀ ↔ j = 2 := by unfold k lastG; split <;> omega
  change a = (if k = lastG k₀ then m else zero A) at e
  simp only [eq] at e
  exact ⟨_,by rw [e]; exact tr₀.marks.get (Nat.zero_le _) n⟩

#print axioms Exposure.spine
#print axioms Exposure.labels

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
