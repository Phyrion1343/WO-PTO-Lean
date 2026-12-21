import OneYTruth.WeakTR.PortWeightSum

/-! A partial correspondence of columns gives the same correspondence after sorting by marks. -/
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

structure Pairs (D C₀ C₁ : Class₂ A) (d e : Obj A) : Prop where
  low : WRel D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)
  eq : ∀ {i v j}, D i v → (C₀ i j ↔ C₁ v j)

def Ranks (D : Class₂ A) (g h i j : Obj A) :=
  ∃ u v, D u v ∧ lookup g u i ∧ lookup h v j

theorem ranks_def (low : WRel D) (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (i₀ : Shown B Γ l) (j₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Ranks D (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (low (h1.comp (m2.ground B)) h2)
      (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) (i₀.comp ((m1.trans m2).ground B))))
      (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry h2 (j₀.comp ((m1.trans m2).ground B)))))))


variable (ts : Terms C₀ d T) (us : Terms C₁ e T) (pr : Pairs D C₀ C₁ d e)
include ts us pr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Pairs.order (p : D i v) (q : D j w) :
    AheadOf C₀ i j ↔ AheadOf C₁ v w := by
  obtain ⟨_,a⟩ := (ts.exactDom _).mp (pr.ends p).1
  obtain ⟨_,b⟩ := (ts.exactDom _).mp (pr.ends q).1
  rw [ts.by_mark a b,us.by_mark ((pr.eq p).mp a) ((pr.eq q).mp b),pr.lt p q]

variable (idx : Positions d (AheadOf C₀) g t) (idy : Positions e (AheadOf C₁) h u)
include idx idy

theorem Pairs.sorted : Pairs (Ranks D g h) (Sorted C₀ g) (Sorted C₁ h) t u := by
  refine ⟨ranks_def s pr.low (.const _ g) (.const _ h),?_,?_,?_⟩
  · rintro i v ⟨_,_,_,p,q⟩
    exact ⟨(idx.onto _).mpr ⟨_,p⟩,(idy.onto _).mpr ⟨_,q⟩⟩
  · rintro i j v w ⟨_,_,a,p,q⟩ ⟨_,_,b,r,t'⟩
    rw [idx.lt (ts.order s) p r,idy.lt (us.order s) q t',pr.order ts us a b]
  rintro i v j ⟨_,_,a,p,q⟩
  constructor
  · rintro ⟨_,r,b⟩
    obtain rfl := idx.injective (ts.order s) p r
    exact ⟨_,q,(pr.eq a).mp b⟩
  rintro ⟨_,r,b⟩
  obtain rfl := idy.injective (us.order s) q r
  exact ⟨_,p,(pr.eq a).mpr b⟩

omit idx idy in
theorem Pairs.same (bk : Bank op T (zero A) cap)
    (left : ∀ i, mem i d → ∃ j, D i j) (right : ∀ j, mem j e → ∃ i, D i j)
    (q : NaturalSum op C₀ x) (r : NaturalSum op C₁ y) : x = y := by
  obtain ⟨_,_,p₀,m⟩ := ts.unsort s q
  obtain ⟨_,_,p₁,n⟩ := us.unsort s r
  have a := pr.sorted s ts us p₀ p₁
  refine Matches.same s bk (ts.sorted_valid s p₀) (ts.count s p₀) (us.count s p₁)
    (D:=Ranks D _ _) ⟨a.low,a.ends,a.lt,?_,?_,a.eq⟩ m n
  · rintro i j _ ⟨k,b,_⟩
    obtain ⟨v,h⟩ := left _ (p₀.domain.domain b)
    obtain ⟨_,l,_⟩ := p₁.at_point (pr.ends h).2
    exact ⟨_,_,_,h,b,l⟩
  rintro i j _ ⟨k,b,_⟩
  obtain ⟨v,h⟩ := right _ (p₁.domain.domain b)
  obtain ⟨_,l,_⟩ := p₀.at_point (pr.ends h).1
  exact ⟨_,_,_,h,l,b⟩

#print axioms Pairs.same

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
