import OneYTruth.WeakTR.PortDivideMark

/-! Reindex the two sets of local columns and each entire row of tickets along the actual copy map. -/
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


variable (lg : AddressMap x d c a' g d' h)
include lg

def RepSet (g t t' : Obj A) := ∀ v, mem v t' ↔ ∃ k i, Image g k i v ∧ mem i t

def Carried (g t t' : Obj A) :=
  ∀ ⦃k i v j m w⦄, Image g k i v → (Tick t' v j m w ↔ Tick t i j m w)

omit lg in
theorem repSet_low (h₀ : Shown B Γ p) (t₀ : Shown B Γ q) (v₀ : Shown B Γ l) :
    Defined B Γ (fun τ => ∃ k i, Image (p τ) k i (l τ) ∧ mem i (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry ((h1.comp (m2.ground B)).pair h2) (v₀.comp ((m1.trans m2).ground B))))
      (Defined.arithmetic s (h2.mem (t₀.comp ((m1.trans m2).ground B))))))


theorem replicate_set (t : Obj A) : ∃ t', RepSet h t t' := by
  obtain ⟨t',q⟩ := Wide.separate s (P:=fun v => ∃ k i, Image h k i v ∧ mem i t)
    (fun v => repSet_low s (.const _ _) (.const _ _) v) d'
  refine ⟨t',fun v => (q _).trans ⟨And.right,fun r => ⟨?_,r⟩⟩⟩
  obtain ⟨_,_,p,_⟩ := r
  exact lg.bound s p

omit [Nonempty R] in
theorem RepSet.at_image (set : RepSet h t t') (p : Image h k y v) :
    mem v t' ↔ mem y t := by
  rw [set]
  constructor
  · rintro ⟨_,_,q,n⟩
    exact lg.origin_eq s q p ▸ n
  exact fun n => ⟨_,_,p,n⟩

def CarryTick (h t a b : Obj A) :=
  ∃ k y v j, a = pair v j ∧ Image h k y v ∧ lookup t (pair y j) b

omit lg in
theorem carryTick_low (h₀ : Shown B Γ p) (t₀ : Shown B Γ q) (a₀ : Shown B Γ l) (b₀ : Shown B Γ α) :
    Defined B Γ (fun τ => CarryTick (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h3.comp (m4.ground B)).pair h4)))
      (Defined.and (Defined.arithmetic s ((h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair (h2.comp ((m3.trans m4).ground B))) (h3.comp (m4.ground B))))
      (Defined.arithmetic s ((t₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry ((h2.comp ((m3.trans m4).ground B)).pair h4) (b₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))


theorem carry_tickets (t : Obj A) : ∃ t', Carried h t t' := by
  obtain ⟨u,n,cl⟩ := SetTree.closed t
  obtain ⟨r,pr⟩ := Ports.rows s d' u
  have low : WRel (CarryTick h t) := fun i j => carryTick_low s (.const _ _) (.const _ _) i j
  obtain ⟨z,eq⟩ := table s (J:=CarryTick h t) low r u
  refine ⟨z,?_⟩
  intro k y v j m w p
  constructor
  · intro q
    obtain ⟨_,_,_,_,_,_,e,a,b⟩ := (eq _ _).mp q
    obtain ⟨rfl,rfl⟩ := pair_split e
    obtain rfl := lg.origin_eq s p a
    exact b
  intro q
  have a := in_graph cl n q
  exact (eq _ _).mpr ⟨(pr _).mpr ⟨_,_,rfl,lg.bound s p,(parts cl a.1).2⟩,a.2,
    _,_,_,_,rfl,p,q⟩

#print axioms carry_tickets
#print axioms replicate_set

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
