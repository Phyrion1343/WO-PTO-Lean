import OneYTruth.WeakTR.PortRightBasinInner

/-! An owner inside a gate can heat. Its new seams stay inside while other direct gates remain at height one. -/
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

variable (bas : Basin S x a S.values.length)
include bas

theorem Basin.hot_inside (h : Hot S c H p) (r : a ≤ c) (n : ℕ) :
    Basin (expand S n) x a (expand S n).values.length := by
  have e := h.lt
  have m : last S < S.values.length := by unfold last at *;omega
  have q : x < c := bas.1.trans_le r
  have fixed (j : ℕ) : h.atCol j x = x := (cut h.hit).parentCopy_good j q
  have one (y : ℕ) (l : a ≤ y) (t : y < last S) :
      InGate (expand S n) x a y := by
    have z := frozen S n
    rcases bas.2.2.2 y l (t.trans m) with ⟨g,v⟩|⟨z',b,v⟩
    · exact .inl ⟨⟨(z.height t).symm.trans g.height,(z.topValue t).symm.trans g.tip⟩,
        ((z.rows 0).2 _ t).symm.trans v⟩
    exact .inr ⟨_,b,((z.rows 0).2 _ t).symm.trans v⟩
  refine ⟨bas.1,by rw [h.hit.width];exact r.trans (e.le.trans (Nat.le_add_right _ _)),le_rfl,?_⟩
  intro v l t
  obtain ⟨j,y,u,w,rfl⟩ := old_column h.hit t
  have z := (col_bound h.hit r j y).mp l
  change InGate _ _ _ (h.atCol j y)
  rcases lt_trichotomy y c with o|rfl|o
  · rw [show h.atCol j y = y from (cut h.hit).parentCopy_good j o]
    exact one _ z w
  · cases j with
    | zero =>
      rw [show h.atCol 0 y = y from (cut h.hit).parentCopy_zero _]
      exact one _ z w
    | succ j =>
      have b₀ : anc S 0 y (last S) := down (show anc S H y (last S) from
        .direct (h.leaf.inner H h.pos (Nat.lt_succ_self _))) (Nat.zero_le _)
      have i : y ≤ p := not_lt.mp fun l => no_through h.leaf.bottom l b₀
      refine .inr ⟨_,(col_bound h.hit r j _).mpr (r.trans i),?_⟩
      rw [h.seam_row u,show sourceRow H j 0 = 0 from if_pos h.pos,
        show par S 0 (last S) = some p from h.leaf.bottom]
      rfl
  by_cases b : h.ctx.InCone y
  · have d : anc S 0 c y := by
      rw [h.cone_iff] at b
      exact down (b.resolve_left (by omega)) (Nat.zero_le _)
    rcases bas.2.2.2 y z (w.trans m) with ⟨_,i⟩|⟨v,b',i⟩
    · exact (no_through i q d).elim
    refine .inr ⟨_,(col_bound h.hit r j _).mpr b',?_⟩
    rw [h.reference_row u o w.le (fun e => (w.ne e).elim) b,
      show sourceRow H j 0 = 0 from if_pos h.pos,i]
    rfl
  have leg := h.side_row u w b 0
  rcases bas.2.2.2 y z (w.trans m) with ⟨t,i⟩|⟨v,b',i⟩
  · exact .inl ⟨⟨by rw [h.height u w,if_neg b,t.height],(h.tip u w).trans t.tip⟩,by
      rw [leg,i,Option.map_some,fixed]⟩
  exact .inr ⟨_,(col_bound h.hit r j _).mpr b',by rw [leg,i];rfl⟩

#print axioms Basin.hot_inside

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
