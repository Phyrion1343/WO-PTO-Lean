import OneYTruth.WeakTR.PortSingleReflect

/-! Well-foundedness of the one-group diagram with arbitrary bounded marks. -/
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


def SingleRun (t x y : Obj A) := SingleMove x y ∧ BoundedMarks t x ∧ BoundedMarks t y

theorem single_run_low (t : Obj A) : WRel (SingleRun t) :=
  fun p q => (singleMove_low s A p q).and
    ((boundedMarks_low s (.const _ _) p).and (boundedMarks_low s (.const _ _) q))

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs


theorem Reserve.single_sound (pos : mem (zero A) b)
    (q : ReflectsSingle op cost 0 b bound Θ₀ cap x y)
    (bad : Bad (SingleRun top) x) : Bad (LockedPlay K bound) y := by
  have lo : WRel (SingleRun top) := single_run_low s top
  refine simulate s lo (RunMove.low s (rs.book.wide s) _ _)
    (L:=ReflectsSingle op cost 0 b bound Θ₀ cap)
    (fun p q => reflectsSingle_def s rs.coords.wide rs.weights.wide _ _ _ _ _ p q)
    ?_ q bad
  rintro _ _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,full,cd⟩ b
  obtain ⟨z,⟨⟨fr,_,_,_,_,eq,_,step⟩,l,r⟩,new⟩ := (Bad.iff_step s lo).mp b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,first,disp,k⟩ :=
    cd.read.single_paid s rs pos full (BoundedMarks.unpack.mp l) step fr r
  obtain ⟨_,code⟩ := disp.code s rs pos
  exact ⟨_,_,new,⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,first,code⟩,k⟩

theorem Reserve.single_good (cfg : Remainder 0 b c w g t m p₀ f l₀)
    (frm : Frame (slot A 3) p₀ f l₀) :
    ¬Bad (SingleRun top) (Diagram (slot A 3) p₀ f l₀) := by
  obtain ⟨_,_,_,_,dv,h⟩ := cfg.initial s rs frm
  obtain ⟨_,code⟩ := dv.code s rs cfg.pos
  exact fun bad => h (rs.single_sound s cfg.pos
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,⟨z_one A,fun _ v q => (cfg.only v q).symm ▸ z_one A⟩,code⟩ bad)

#print axioms Reserve.single_good

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
