import OneYTruth.WeakTR.PortLocalStaff

/-! The only working red g in the remainder is the actual last column. -/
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

variable (cfg : Remainder k₀ b c w g t m p₀ f l₀)
include cfg

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Remainder.staff : Staff k₀ (slot A (tailSize k₀)) p₀ f l₀ (tag₁ A) := by
  intro x m
  obtain rfl : x = zero A := ((later_one A).2 _ m).resolve_left (SetTree.zero _ _)
  refine ⟨_,cfg.rest,?_⟩
  rintro i ⟨n,l,⟨v,a⟩,_⟩ j nj ed
  obtain ⟨k,u,rfl⟩ := (below_slot _ _ _).mp n
  obtain ⟨r,t,rfl⟩ := (below_slot _ _ _).mp nj
  obtain ⟨r',t',_,eq,e⟩ := cfg.parent.read.mp ed
  obtain rfl := slot_inj eq
  have y := (slot_lt A _ _).mp (show mem (slot A k) (slot A r) from e.symm ▸ parent_lt A t')
  have b := (slot_lt A _ _).mp l
  unfold tailSize at u t
  have h := cfg.marks.get (Nat.zero_le k) u
  have e := (pair_split (cfg.marks.unique h a)).1
  simp only [role,if_neg (show k ≠ 0 by omega),if_pos (show k % 3 = 1 by omega)] at e
  exact tag₀₁ A (pair_split e).2

theorem Remainder.labels : OrdMarks (slot A (tailSize k₀)) l₀ := by
  rintro i z _ ⟨_,h⟩
  obtain ⟨j,_,_,rfl,e⟩ := cfg.marks.read.mp h
  have k := (pair_split e).2
  rw [k]
  split
  · exact cfg.price
  exact zero_ord _

theorem Remainder.rest_word (p : lookup f i v) (n : i ≠ zero A) :
    (Uniform (zero A) c (Addr (zero A)) v ∨
      Uniform (zero A) (tag₁ A) (Addr (zero A)) v) := by
  obtain ⟨j,_,_,rfl,rfl⟩ := cfg.words.read.mp p
  rw [letter,if_neg (show j ≠ 0 by rintro rfl; exact n rfl)]
  split
  · exact .inr cfg.tip
  exact .inl cfg.chips

theorem Remainder.record (frm : Frame (slot A (tailSize k₀)) p₀ f l₀) :
    SimpleRecord b (Diagram (slot A (tailSize k₀)) p₀ f l₀) := by
  have all (i v) (p : lookup f i v) (n : i ≠ zero A) :
      ∃ r, Uniform (zero A) r (Addr (zero A)) v :=
    (cfg.rest_word p n).elim (fun u => ⟨_,u⟩) (fun u => ⟨_,u⟩)
  refine ⟨⟨_,_,_,_,_,rfl,frm,cfg.root,cfg.base.locked,?_,?_⟩,
    ⟨_,_,_,_,rfl,cfg.labels⟩,Scope.at_diagram.mpr ?_,SimpleState.at_diagram.mpr ?_⟩
  · intro i m h
    by_contra u
    obtain ⟨_,k⟩ := cfg.parent.rooted _ m u
    exact h _ k
  · intro i m h
    obtain ⟨_,p⟩ := frm.word m
    rcases cfg.rest_word p h with k|k
    · exact ⟨_,_,p,_,_,k.2 _ ⟨z_one _,first_le cfg.high (cfg.high.1 _ cfg.next.1 _ cfg.pos)⟩⟩
    exact ⟨_,_,p,_,_,k.2 _ ⟨z_one _,.inr rfl⟩⟩
  · intro i v p
    by_cases h : i = zero A
    · subst i
      obtain rfl := cfg.words.unique p cfg.root
      refine Narrow.iff_letter.mpr ?_
      rintro _ _ ⟨_,_,q⟩ _
      exact (cfg.base.locked.1.span q).2
    obtain ⟨_,u⟩ := all _ _ p h
    exact AllReal.narrow (fun _ _ r => ⟨_,uniform_letter u r⟩)
  intro i v p
  by_cases h : i = zero A
  · subst i
    obtain rfl := cfg.words.unique p cfg.root
    exact cfg.base.simple
  obtain ⟨_,u⟩ := all _ _ p h
  exact fun _ _ r => .inl ⟨_,uniform_letter u r⟩
end

#print axioms Remainder.record
#print axioms Remainder.staff

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
