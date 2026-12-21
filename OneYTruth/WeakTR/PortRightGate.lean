import OneYTruth.WeakTR.PortRightLowerMark

/-! A direct bottom payment is one legal split of the exposed visible host. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.gate (low : WRel D) (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (cut : D x x') (ex : Exposed d p₀ l₀ x m) (below : mem a m)
    (bound : ∀ i j, D i j → mem j u')
    (mv : Motion ht₀ M ι₀ ι₁ (zero A) (zero A) x' u' c) :
    ∃ g g' e p₂ W₀ l₂, RightMove (Diagram d p₀ f l₀) (Diagram e p₂ W₀ l₂) ∧
      Matches ht₀ M ι₁ (Twin D g g') e p₂ W₀ l₂ ∧
      ∃ b b' e' h h', AddressMap x d c b g e h ∧ AddressMap x' u' c b' g' e' h' ∧
        SiblingData l₀ g x m e l₂ ∧ ∀ k v, Image h k x v → MarkAt l₂ v a := by
  obtain ⟨_,_,_,v⟩ := layout s mt₀.frm.size mv.small (mt₀.ends cut).1
  obtain ⟨_,sm⟩ := v.addresses s
  obtain ⟨_,_,_,w⟩ := layout s mv.old mv.small (bound _ _ cut)
  obtain ⟨_,lg⟩ := w.addresses s
  have win : BlockMap D x d x' u' :=
    ⟨low,mt₀.single,mt₀.all,fun h _ => bound _ _ h,fun h q => mt₀.order h q,cut⟩
  have rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c _ _ _ _ _ _ _ _ :=
    ⟨mt₀,win,mv,sm,lg⟩
  obtain ⟨_,lab,z⟩ := lower_label s mt₀.frm sm below
  obtain ⟨_,ed⟩ := sibling_edges s mt₀.frm sm cl nums
  obtain ⟨_,wd⟩ := sibling_words s mt₀.frm sm
  obtain ⟨r,t⟩ := rep.split s ex ed wd lab
  exact ⟨_,_,_,_,_,_,r,t,_,_,_,_,_,sm,lg,lab,z⟩
#print axioms Matches.gate

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
