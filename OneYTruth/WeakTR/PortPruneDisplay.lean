import OneYTruth.WeakTR.PortPruneWords

/-! Trimming both diagrams preserves the whole display, with the original tickets. -/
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


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

variable (sh : Prune e p₁ f' l₁ v m p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u)
include cut sh dv at₀

include cutr

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Prune.payload : Payload (Short D v) bound reds' p₂ l₂ W₁ l₃ := by
  have au := dv.audience.spine
  have owned {i x c} (n : mem i v) (t : Owned f' i x c) : Owned W₁ i x c :=
    fun _ _ => (sh.link n).trans (t _ _)
  constructor
  · intro i y j x k p r a l
    have n := (au.lt p.2 at₀).mp p.1
    have t := (au.lt r.2 at₀).mp r.1
    obtain ⟨z,b⟩ := dv.payload.1 p.2 r.2 (cut.belongs n a) ((cut.lab.kind n).mpr l)
    unfold ChipView
    rw [cutr.test t]
    constructor
    · intro g
      obtain ⟨q,u,w⟩ := z g
      exact ⟨(sh.lab.kind p.1).mp q,(sh.size p.1).mpr u,owned p.1 w⟩
    intro g
    obtain ⟨q,_,h,u,w⟩ := b g
    exact ⟨(sh.lab.kind p.1).mp q,_,(sh.height r.1).mpr h,(sh.size p.1).mpr u,owned p.1 w⟩
  intro i y j x p r a l
  have n := (au.lt p.2 at₀).mp p.1
  obtain ⟨q,m,h⟩ := dv.payload.2 p.2 r.2 (cut.viaT n a) ((cut.lab.kind n).mpr l)
  exact ⟨(sh.lab.kind p.1).mp q,(sh.size p.1).mpr m,owned p.1 h⟩

include cuth
theorem Prune.display (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy u l₂ T)
    (bk : Bank cost T (zero A) Θ₀) :
    Display op cost k₀ (Short D v) b bound Θ₀ cap u p₂ W₀ l₂ homes' reds' tickets v p₃ W₁ l₃ := by
  have n := dv.audience.not_asleep at₀
  exact ⟨cut.tgt,cut.localRows s cuth cutr dv.rows,
    cut.ticketRows s cuth cutr dv.rows dv.bill dv.staff n mrk mrk' bk,
    cut.staff cutr dv.staff n,sh.tgt.tables,cut.audience s cutr sh dv at₀,
    cut.links cuth sh dv at₀,cut.sizes cuth cutr sh dv at₀,
    cut.letters cuth cutr sh dv at₀,cut.payload cutr sh dv at₀⟩

#print axioms Prune.display

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
