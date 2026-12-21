import OneYTruth.WeakTR.PortHeatPrices

/-! Realizing the copied tickets as an internal table, with the copy index irrelevant on the frozen prefix. -/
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

variable {r₂ : Obj A}

def HeatData (F : N → Obj A) (f l r x h reds r' m₀ tickets a b : Obj A) :=
  ∃ k y v j m w, a = pair v j ∧ b = pair m w ∧ Image h k y v ∧
    HeatTick F f l r x reds r' m₀ tickets k y j m w

theorem heatData_low (idx : Indexed F) (f l₀ r x h reds r' m₀ tickets : Obj A) (a₀ : Shown B Γ p) (b₀ : Shown B Γ q) :
    Defined B Γ (fun τ => HeatData F f l₀ r x h reds r' m₀ tickets (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    exact (Defined.and (Defined.arithmetic s ((a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair (h4.comp ((m5.trans m6).ground B)))))
      (Defined.and (Defined.arithmetic s ((b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h5.comp (m6.ground B)).pair h6)))
      (Defined.and (Defined.arithmetic s ((Expr.const _ h).entry ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))) (h3.comp ((m4.trans (m5.trans m6)).ground B))))
      (heatTick_low s idx f l₀ r x reds r' m₀ tickets (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h4.comp ((m5.trans m6).ground B)) (h5.comp (m6.ground B)) h6)))))


def Reticket (F : N → Obj A) (f l r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap : Obj A) :=
  ∀ ⦃k y v j m w⦄, Image h k y v → HasPlace W₀ j v →
    (Tick tickets' v j m w ↔ mem m Θ₀ ∧ mem w cap ∧ HeatTick F f l r x reds r' m₀ tickets k y j m w)

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot


theorem Burn.index_swap (p : Image h k y v) (q : Image h k' y v)
    (a : HeatTick F f l₀ r x reds r' m₀ tickets k y j m w) :
    HeatTick F f l₀ r x reds r' m₀ tickets k' y j m w := by
  by_cases cone : Cone f l₀ r x y
  · have l := cone.range s hot.src (hot.member p)
    obtain rfl := (pair_split (hot.map.pos.injective hot.map.order
      (hot.map.block p l) (hot.map.block q l))).1
    exact a
  rcases a with ⟨t,_⟩|⟨i,v,b,t,u⟩
  · exact (cone t).elim
  exact .inr ⟨_,_,.inr (b.resolve_left (fun z => cone z.1)),t,
    .inr (u.resolve_left (fun z => cone z.1))⟩

theorem Burn.ledger (idx : Indexed F) (reds r' m₀ tickets Θ₀ cap : Obj A) :
    ∃ t, Reticket F f l₀ r x h reds r' m₀ tickets W₀ t Θ₀ cap := by
  obtain ⟨pool,n,cl⟩ := SetTree.closed W₀
  obtain ⟨dom,p⟩ := Ports.rows s d' pool
  obtain ⟨ran,q⟩ := Ports.rows s Θ₀ cap
  have low : WRel (HeatData F f l₀ r x h reds r' m₀ tickets) :=
    heatData_low s idx f l₀ r x h reds r' m₀ tickets
  obtain ⟨t',e⟩ := table s (J:=HeatData F f l₀ r x h reds r' m₀ tickets) low dom ran
  refine ⟨t',?_⟩
  intro k y v j m w a b
  constructor
  · intro l
    obtain ⟨_,z,_,_,_,_,_,_,u,t,d,g⟩ := (e _ _).mp l
    obtain ⟨rfl,rfl⟩ := pair_split u
    obtain ⟨rfl,rfl⟩ := pair_split t
    obtain rfl := hot.map.origin_eq s a d
    obtain ⟨_,_,v,m₁,w₁⟩ := (q _).mp z
    obtain ⟨rfl,rfl⟩ := pair_split v
    exact ⟨m₁,w₁,hot.index_swap s d a g⟩
  rintro ⟨n₀,n₁,z⟩
  obtain ⟨_,_,l,_,_,t,o,up⟩ := b
  have r := (in_word cl (in_graph cl n l).2 t).2.1
  have c := up.elim (fun h => cl.trans _ r _ h) (fun h => h.symm ▸ r)
  exact (e _ _).mpr ⟨(p _).mpr ⟨_,_,rfl,hot.map.bound s a,c⟩,
    (q _).mpr ⟨_,_,rfl,n₀,n₁⟩,_,_,_,_,_,_,rfl,rfl,a,z⟩

#print axioms Burn.ledger

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
