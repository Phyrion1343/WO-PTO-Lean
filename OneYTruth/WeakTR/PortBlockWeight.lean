import OneYTruth.WeakTR.PortBlockAudience

/-! Direct G children of each F copy correspond to precisely the original children below the removed tip. -/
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


variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp


omit [Nonempty R] in
theorem BlockCopy.roll (p : Image g k i v) (t : DirectG d' p₂ l₂ v w m) :
    ∃ j, Image g k j w ∧ DirectG u p₀ l₀ i j m := by
  obtain ⟨_,_,_,n,a⟩ := cp.map.all s t.1
  obtain ⟨_,b,_⟩ := cp.map.canonical s a
  have lab := (label_at cp.map cp.lab b).mp t.2.2
  obtain ⟨_,q,l⟩ := cp.pull b (cp.root.off_chip cp.src.data.single (.inr ⟨_,lab⟩)) t.2.1
  obtain ⟨rfl,rfl⟩ := pair_split (cp.map.pos.injective cp.map.order p q)
  exact ⟨_,b,n,l,lab⟩

variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
include mrk mrk' bk

theorem BlockCopy.fee_eq (p : Image g k i v)
    (a : Fee cost u p₀ l₀ i y) (q : Fee cost d' p₂ l₂ v z) : y = z := by
  obtain ⟨d₀,ts⟩ := direct_terms s cp.src mrk (.inl cp.tip.1.1) i
  obtain ⟨d₁,us⟩ := direct_terms s cp.tgt mrk' (.inr rfl) v
  let E (j w : Obj A) := Image g k j w ∧ mem j d₀
  have eq {j w m} (r : Image g k j w) :
      DirectG u p₀ l₀ i j m ↔ DirectG d' p₂ l₂ v w m := by
    constructor
    · rintro ⟨_,e,l⟩
      exact ⟨(cp.map.pos.onto _).mpr ⟨_,r⟩,
        same_edge s cp.map (.inr ⟨cp.ed,cp.lab⟩) r p
          (cp.root.off_chip cp.src.data.single (.inr ⟨_,l⟩)) e,
        (label_at cp.map cp.lab r).mpr l⟩
    intro t
    obtain ⟨_,h,b⟩ := cp.roll s p t
    exact (pair_split (cp.map.pos.injective cp.map.order h r)).2 ▸ b
  have pr : Pairs E (DirectG u p₀ l₀ i) (DirectG d' p₂ l₂ v) d₀ d₁ := by
    refine ⟨fun j w => (image_low s g k j w).and (Defined.arithmetic s (j.mem (.const _ d₀))),
      ?_,fun r l => tile_before cp.map r.1 l.1,fun r => eq r.1⟩
    rintro j w ⟨r,m⟩
    obtain ⟨_,t⟩ := (ts.exactDom _).mp m
    exact ⟨m,(us.exactDom _).mpr ⟨_,(eq r).mp t⟩⟩
  refine pr.equal_weight s ts bk us ?_ ?_ a q
  · intro j m
    obtain ⟨_,t⟩ := (ts.exactDom _).mp m
    obtain ⟨_,r⟩ := later_tile s cp.map p (.inl (cp.src.tree.back (cp.old t.1) t.2.1)) t.1
    exact ⟨_,r,m⟩
  intro w m
  obtain ⟨_,t⟩ := (us.exactDom _).mp m
  obtain ⟨_,r,l⟩ := cp.roll s p t
  exact ⟨_,r,(ts.exactDom _).mpr ⟨_,l⟩⟩

theorem BlockCopy.fee_le (p : Image g k i v)
    (a : Fee cost d p₀ l₀ i y) (q : Fee cost d' p₂ l₂ v z) : Le z y := by
  obtain ⟨_,pr⟩ := fee_exists s cp.src mrk bk (.inl cp.tip.1.1) i
  obtain rfl := cp.fee_eq s mrk mrk' bk p pr q
  by_cases h₀ : lookup p₀ u i ∧ Kind l₀ u (chipG A)
  · exact .inl (fee_consume s cp.src mrk bk cp.tip.1 h₀.1 h₀.2 a pr)
  have eq : DirectG u p₀ l₀ i = DirectG d p₀ l₀ i := by
    funext j m
    apply propext
    exact ⟨fun h => ⟨cp.old h.1,h.2⟩,
      fun h => ⟨cp.stay h.1 (by rintro rfl; exact h₀ ⟨h.2.1,_,h.2.2⟩),h.2⟩⟩
  unfold Fee at pr
  rw [eq] at pr
  exact .inr (fee_single s cp.src mrk bk (.inr rfl) pr a)

#print axioms BlockCopy.fee_le

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
