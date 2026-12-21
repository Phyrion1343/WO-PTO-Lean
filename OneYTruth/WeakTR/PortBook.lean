import OneYTruth.WeakTR.PortGame

/-! Weak recursion for a given interval (§2.2). Only the endpoint of the current stage is used by the local test. -/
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


def Test (J : Class₂ A) (a : Obj A) := RunMove (prior J a) (tag₀ A) a

def portRules (s : Source.Model true B) (A : Numbers B) : Rules A where
  shape := IsTemplate
  localMove := fun J => RunMove J (tag₀ A)
  legal := fun x y => isTemplate_def s x y
  low := by
    intro X Γ H i h a Y Δ π p q m u v
    exact play_def s (H:=H ∘ π) (Spacing.reindex (G:=H) h m)
      (.const _ (tag₀ A)) (a.comp (m.ground B)) u v

def Directory (a : Obj A) (J : Class₂ A) := (portRules s A).Book a J

theorem directory (o : IsOrd a) : ∃ J, Directory s a J := (portRules s A).book s o

theorem RunMove.low (p : WRel J) (o a : Obj A) : WRel (RunMove J o a) :=
  fun x y => play_def s (H:=fun _ => J) (fun _ r t => p r t)
    (.const _ o) (.const _ a) x y

theorem Test.low (p : WRel J) (a : Obj A) : WRel (Test J a) := by
  apply RunMove.low s
  exact fun i x => (Defined.arithmetic s (i.mem (.const _ a))).and (p i x)

variable (book₀ : Directory s a J)
include book₀

theorem Directory.wide : WRel J := Rules.Book.wide book₀

theorem Directory.entry (i : mem d a) :
    J d x ↔ IsTemplate d x ∧ ¬Bad (Test J d) x :=
  Rules.Book.at_port book₀ i

theorem Directory.grow (o : IsOrd b) (k : ∀ i, mem i a → mem i b) :
    ∃ K, Directory s b K ∧ ∀ i, mem i a → ∀ x, J i x ↔ K i x :=
  Rules.Book.grow s book₀ o k

omit book₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RunMove.unpack {o : Obj A} :
    RunMove J o a (Diagram d p₀ f l₀) z ↔ Framed z ∧ Frame d p₀ f l₀ ∧ Turn J o a d p₀ f l₀ z := by
  constructor
  · rintro ⟨q,_,_,_,_,e,y⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
    exact ⟨q,y⟩
  exact fun h => ⟨h.1,_,_,_,_,rfl,h.2⟩

#print axioms Directory.grow
#print axioms Directory.entry

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
