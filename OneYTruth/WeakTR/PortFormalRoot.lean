import OneYTruth.WeakTR.PortTreeStop

/-! §4. The all-formal root follows from the locked version by §2.3. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem accepted_empty (d r b : Obj A) :
    Accepted (Endorsed J) (zero A) d r b :=
  fun _ _ _ _ _ h => (SetTree.zero _ _ (SetTree.entry_iff.mp h)).elim

theorem qualify_formal (bk : Directory s a J) (ba : mem b a) (pos : mem (zero A) b)
    (sv : Saves b x) (cmp : MakeA (zero A) b b b x y)
    (locked : ¬Bad (LockedPlay J b) x) : J b y := by
  have n : WordAt b b b b := ⟨member_ord (Rules.Book.dom bk) ba,pos,.inr rfl,.inr rfl,.inr rfl⟩
  have ih := accepted_empty (J:=J) b b b
  refine (bk.entry s ba).mpr ⟨cmp.template,?_⟩
  intro bad
  obtain ⟨_,z,c,l⟩ := cmp.direct sv n
  have test := formal_reduction s bk ba n z c ih _ l cmp.labelled.2 bad
  have simple := transfer_bad s (head_pays n ih (fun _ _ => accepted_empty _ _ _)) (head_low s _ _ _ _) (head_off _ _ _ _)
    (bk.wide s) (bk.prior s b) (cmp.compare sv n) (o:=tag₂ A) test
  exact locked (focus_reduction s (bk.wide s) b _ sv cmp.labelled.1 simple)

#print axioms qualify_formal

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
