import OneYTruth.WeakTR.PortTicketRed

/-! §4.3 and §5.2. Recoloring the last owner preserves all old row endpoints and all ticket values. -/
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


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

def Awaken (reds x reds' : Obj A) := ∀ i, mem i reds' ↔ mem i reds ∧ i ≠ x

theorem awaken (reds x : Obj A) : ∃ reds', Awaken reds x reds' :=
  Wide.separate s (P:=fun v => v ≠ x) (fun v => (Defined.arithmetic s (v.eq (.const _ x))).neg) reds

variable (nap : Rest d p₀ f l₀ x k₀ z) (end₀ : Register.Later z d)
include src nap end₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rest.no_later (ny : mem y d) (p : Ordinary l₀ y) : Le y x := by
  have ox := member_ord src.tree.ord nap.1.1
  have le := nap.1.2.1.start ox
  rcases SetTree.Build.compare _ _ (member_ord src.tree.ord ny) (le.ord ox) with m|m|m
  · exact .inl m
  · exact .inr m
  exact (nap.1.off src ⟨m,end₀.2 _ ny⟩ p).elim

omit [Nonempty R] in
theorem Rest.no_peak (ny : mem y d) (p : Ordinary l₀ y) (l : HasPlace f i y)
    (q : Peak f i y x) : False := by
  have m := nap.no_later src end₀ ny p
  have r := Cone.range s src (show Cone f l₀ i x y from ⟨p,q.1⟩) ny
  obtain rfl := r.same m (member_ord src.tree.ord ny)
  exact missing_top src q.2 l

include rows

omit [Nonempty R] in
theorem LocalRows.wake (w : Awaken reds x reds') : LocalRows b d f l₀ homes reds' := by
  refine ⟨fun _ a => rows.1 _ ((w _).mp a).1,?_,rows.2.2⟩
  intro y r
  obtain ⟨n,c,l,q⟩ := rows.2.1 _ r
  refine ⟨n,c,l,?_⟩
  intro i h p
  obtain ⟨v,z,k,t⟩ := q _ h p
  refine ⟨_,z,k,fun a => (w _).mpr ⟨t ((w _).mp a).1,?_⟩⟩
  rintro rfl
  exact nap.no_peak s src end₀ n (.inl c.1) p z

include bill

omit [Nonempty R] in
theorem TicketRows.wake (w : Awaken reds x reds') :
    TicketRows op cost k₀ b d p₀ f l₀ homes reds' tickets Θ₀ cap := by
  refine ⟨bill.1,?_,bill.2.2⟩
  intro y i m v a r hi p h q
  have k := bill.2.1 _ _ _ _ _ r hi p h q
  refine ⟨fun n => k.1 (fun b => n ((w _).mpr ⟨b,?_⟩)),fun _ u => k.2 _ ((w _).mp u).1⟩
  rintro rfl
  obtain ⟨n,c,_⟩ := rows.2.1 _ r
  exact nap.no_peak s src end₀ n (.inl c.1) p q

#print axioms TicketRows.wake
#print axioms LocalRows.wake

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
