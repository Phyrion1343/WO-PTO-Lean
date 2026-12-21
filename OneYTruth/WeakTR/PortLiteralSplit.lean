import OneYTruth.WeakTR.PortSingleWork

/-! The last copy of a block cut at a literal one has the signature of the deletion successor. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}


theorem flat_panel (h : Hit S 0 0 a) (n : ℕ) :
    Panel (expand S n) (expand S (n+1)) 0 0 := by
  have e := Cold.short_width h n
  have v : (expand S n).values.length ≤ (expand S (n+1)).values.length := by omega
  refine ⟨Nat.zero_le _,v,?_⟩
  have f : Fixes (expand S n) (expand S (n+1)) (expand S n).values.length := by
    apply word_agrees
    intro y l
    by_cases c : a ≤ y
    · exact (h.flat n c (by rw [← h.width];exact l)).trans
        (h.flat (n+1) c (by rw [← h.width];exact l.trans_le v)).symm
    have d : y < S.values.length-1 := (Nat.lt_of_not_le c).trans (cut_left h)
    exact (expandValues_prefix S.values S.legal n d).trans
      (expandValues_prefix S.values S.legal (n+1) d).symm
  exact fun _ _ l => (signature_fixed f l 0).symm

theorem truncate_sign (h : signatureAt S a x = signatureAt T b y) (n : ℕ) :
    signatureAt S (a+n) x = signatureAt T (b+n) y := by
  have u (p : Option ℕ) (a : ℕ) : localRef (a+n) p = localRef n (localRef a p) := by
    cases p with
    | none => rfl
    | some z =>
      by_cases l : z < a
      · simp [localRef,l,show z < a+n by omega]
      by_cases q : z < a+n
      · simp [localRef,l,q,show z-a < n by omega]
      simp [localRef,l,q,show ¬z-a < n by omega,Nat.sub_sub]
  have r := congrArg Prod.fst h
  have v := congrArg (fun t => t.2.1) h
  refine Prod.ext r (Prod.ext v ?_)
  funext i
  have t : localRef a (par S i x) = localRef b (par T i y) := congrArg (fun t => t.2.2 i) h
  change localRef (a+n) (par S i x) = localRef (b+n) (par T i y)
  rw [u,u,t]

theorem block_last (h : Hit S 0 0 a) (n : ℕ) :
    Seed.SameTail (expand S 0) (expand S n) a (n*(last S-a)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨by rw [h.width,Nat.zero_mul,Nat.add_zero];exact (cut_left h).le,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    have t := Cold.tail h n
    rw [Nat.succ_mul]
    refine ⟨ih.base,by rw [t.size,ih.size,Nat.add_assoc],?_⟩
    intro y l v
    have r : y+n*(last S-a) < (expand S n).values.length := by rw [ih.size];omega
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have m := truncate_sign (t.sign _ (l.trans (Nat.le_add_right _ _)) r) (n*(last S-a))
    exact (by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using m.trans (ih.sign y l v))

end


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
