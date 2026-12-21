import OneYTruth.WeakTR.PortTreeSumLow

/-! Existence of the internally finite sum by adjoining its next partial value. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable (bank₀ : Bank op T (zero A) cap) (valid : Valid R₀ d T)
    (size₀ : mem d (omega A))
include bank₀ valid size₀

theorem total_sum : ∃ x, Sum op R₀ d x ∧ mem x cap := by
  let P i := ∃ f a, Tally op R₀ i f ∧ lookup f i a ∧ mem a cap ∧
    ∀ j b, lookup f j b → Le j i
  have w : Wide P := by
    intro X Γ i i₀
    exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (tally_low s (op:=op) (R₀:=R₀) bank₀.wide valid.low (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).entry (i₀.comp ((m1.trans m2).ground B)) h2))
      (Defined.and (Defined.arithmetic s (h2.mem (Expr.const _ cap)))
      (by
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        refine allObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans m4)).ground B)).entry (h3.comp (m4.ground B)) h4))
          (le_def s (h3.comp (m4.ground B)) (i₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))
  have init : P (zero A) := by
    obtain ⟨f,h⟩ := SetTree.adjoin (zero A) (pair (zero A) (zero A))
    have only (i y) : lookup f i y ↔ i = zero A ∧ y = zero A := by
      rw [lookup,SetTree.adjoin_entry h]
      exact or_iff_right fun p => SetTree.zero _ _ (SetTree.entry_iff.mp p)
    have t := (only _ _).mpr ⟨rfl,rfl⟩
    exact ⟨_,_,⟨t,fun _ _ _ a b => ((only _ _).mp a).2.trans ((only _ _).mp b).2.symm,
      fun _ _ m => (SetTree.zero _ _ m).elim⟩,t,bank₀.start,fun _ _ p => .inr ((only _ _).mp p).1⟩
  have step : ∀ i v, mem i d → mem v (omega A) → Register.Later i v → P i → P v := by
    rintro i v m t r ⟨f,a,k,u,b,mx⟩
    obtain ⟨c,y⟩ := jump_exists bank₀ valid m b
    obtain ⟨g,h⟩ := SetTree.adjoin f (pair v c)
    have entry (i z) : lookup g i z ↔ lookup f i z ∨ i = v ∧ z = c :=
      SetTree.adjoin_entry h _ _
    have ord := member_ord (omega_ord _) t
    have earlier {j z} (p : lookup f j z) := (mx j z p).up ord r.1
    have fresh (z) (p : lookup f v z) : False := SetTree.irrefl _ (earlier p)
    have last₀ := (entry _ _).mpr (.inr ⟨rfl,rfl⟩)
    refine ⟨g,c,⟨(entry _ _).mpr (.inl k.first),?_,?_⟩,last₀,y.in_cap bank₀ valid m b,?_⟩
    · intro j x y l p
      rcases (entry _ _).mp l with l|⟨rfl,rfl⟩ <;> rcases (entry _ _).mp p with p|⟨eq,rfl⟩
      · exact k.unique l p
      · subst j
        exact (fresh _ l).elim
      · exact (fresh _ p).elim
      rfl
    · intro j w l wn s' x p
      have l₀ := ((entry _ _).mp p).resolve_right
        (fun h => SetTree.irrefl _ (h.1 ▸ l))
      rcases r.2 _ l with h|rfl
      · obtain ⟨_,p,q⟩ := k.next _ _ h wn s' _ l₀
        exact ⟨_,(entry _ _).mpr (.inl p),q⟩
      obtain rfl := k.unique l₀ u
      have eq : w = v := Le.same (later_le s' ord r.1 (member_ord (omega_ord _) wn))
        (later_le r (member_ord (omega_ord _) wn) s'.1 ord) ord
      subst w
      exact ⟨_,last₀,y⟩
    intro j z p
    rcases (entry _ _).mp p with p|⟨p,_⟩
    · exact .inl (earlier p)
    exact .inr p
  obtain ⟨_,_,t,k,h,_⟩ := across s (S:=P) w size₀ init step
  exact ⟨_,⟨_,t,k⟩,h⟩

#print axioms total_sum

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
