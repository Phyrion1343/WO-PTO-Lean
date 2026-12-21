import OneYTruth.WeakTR.PortHeatRow

/-! Distinguish the newly inserted interval from the old pivot itself. Recover every old or inserted index uniquely. -/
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


def Insert (c k j : Obj A) := ∃ i, mem i k ∧ Plus c i j

theorem insert_low (c₀ : Shown B Γ p) (k₀ : Shown B Γ q) (j₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Insert (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s (h1.mem (k₀.comp (m1.ground B))))
      (plus_low s (c₀.comp (m1.ground B)) h1 (j₀.comp (m1.ground B)))))


variable (oc : IsOrd c) (ok : IsOrd k) (pos : mem (zero A) c)

include ok
theorem insert_iff (r : Plus c k v) : Insert c k j ↔ Le c j ∧ mem j v :=
  ⟨fun ⟨_,h,a⟩ => ⟨a.le,sum_lt s ok a r h⟩,fun h => sum_before s ok r h.1 h.2⟩

theorem shifted_lt (p : ShiftRow c k i v) (j₀ : Insert c k j) :
    mem v j ↔ mem i c := by
  rcases p with ⟨l,rfl⟩|⟨_,_,r,_,m,t⟩
  · obtain ⟨_,_,q⟩ := j₀
    exact iff_of_true (q.le.down q.ord l) l
  have h := ((insert_iff s ok r).mp j₀).2
  exact iff_of_false (opposite t.ord (.inl (t.le.down t.ord h))) (opposite m.ord m.le)

theorem inserted_lt (p : ShiftRow c k i v) (j₀ : Insert c k j) :
    mem j v ↔ Le c i := by
  rcases p with ⟨l,rfl⟩|⟨_,_,r,_,m,t⟩
  · obtain ⟨_,_,q⟩ := j₀
    exact iff_of_false (opposite q.ord (.inl (q.le.down q.ord l)))
      (fun a => SetTree.irrefl _ (a.down (member_ord (q.le.ord q.ord) l) l))
  exact iff_of_true (t.le.down t.ord ((insert_iff s ok r).mp j₀).2) m.le

theorem ShiftRow.inj (p : ShiftRow c k i v) (q : ShiftRow c k j v) : i = j := by
  rcases p with ⟨l,rfl⟩|⟨_,_,r,o,m,t⟩ <;> rcases q with ⟨h,rfl⟩|⟨_,_,r',o',m',t'⟩
  · rfl
  · exact (opposite t'.ord (r'.le.chain t'.le t'.ord) l).elim
  · exact (opposite t.ord (r.le.chain t.le t.ord) h).elim
  obtain rfl := r.unique s ok r'
  obtain rfl := sum_index s o o' t t'
  exact m.unique s o m'

include oc in
theorem ShiftRow.off (p : ShiftRow c k i v) (q : Insert c k v) : False := by
  rcases p with ⟨h,rfl⟩|⟨_,_,r,_,_,t⟩
  · obtain ⟨_,_,r⟩ := q
    exact SetTree.irrefl _ (r.le.up oc h)
  exact opposite t.ord t.le ((insert_iff s ok r).mp q).2

include oc pos in
theorem heat_cover (o : IsOrd j) :
    Insert c k j ∨ ∃ i, ShiftRow c k i j := by
  rcases SetTree.Build.compare _ _ o oc with l|l
  · exact .inr ⟨_,.inl ⟨l,rfl⟩⟩
  obtain ⟨_,r⟩ := plus s oc ok
  rcases SetTree.Build.compare _ _ o r.ord with y|y
  · exact .inl ((insert_iff s ok r).mpr ⟨l.symm.imp id Eq.symm,y⟩)
  obtain ⟨_,ord₀,p⟩ := sum_offset s (r.le.down r.ord pos) (y.symm.imp id Eq.symm) o
  obtain ⟨_,a⟩ := plus s oc ord₀
  exact .inr ⟨_,.inr ⟨_,_,r,ord₀,a,p⟩⟩

#print axioms heat_cover

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
