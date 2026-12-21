import OneYTruth.WeakTR.PortDirect

/-! Combining the two inductions of §3.1 with the direct-root reduction of §2.3. -/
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

def LockedPlay (J : Class₂ A) (b : Obj A) := RunMove J (tag₁ A) b
def SimplePlay (J : Class₂ A) (b : Obj A) := RunMove J (tag₂ A) b

def Labelled (x : Obj A) :=
  ∃ d p f l, x = Diagram d p f l ∧ OrdMarks d l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Template.ordMarks (h : Template e d p₀ f l₀) : OrdMarks d l₀ := by
  intro i m u v
  obtain ⟨w,k⟩ := h.2.2.1.word u
  exact (h.2.2.2 i w k).2.2 i m u v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MakeA.labelled (h : MakeA t b d r x y) : Labelled x ∧ Labelled y := by
  obtain ⟨_,_,_,_,_,rfl,rfl,h,_⟩ := h
  exact ⟨⟨_,_,_,_,rfl,h.ordMarks⟩,⟨_,_,_,_,rfl,h.ordMarks⟩⟩

def Reduces (J : Class₂ A) (d w : Obj A) :=
  ∀ y, Direct w y → Labelled y → Bad (Test J d) y → Bad (SimplePlay (prior J d) d) y

def Focuses (J : Class₂ A) (b : Obj A) :=
  ∀ x, Saves b x → Labelled x → Bad (SimplePlay J b) x → Bad (LockedPlay J b) x

variable (bk : Directory s a J) (ba : mem b a)
    (closed : Frozen (LockedPlay J b) J b scene top good lib)
    (tab : Archive b good lib t)
include bk ba closed tab

theorem joint (focus : Focuses J b)
    (reduce : ∀ d r w, WordAt b d r b → mem r b → Sealed t d r b w →
      Word (zero A) b w → Accepted (Endorsed J) t d r b → Reduces J d w)
    (n : WordAt b d r e) :
    ∀ out, Candidate b good lib r e out → Endorsed J d (installed t out) := by
  refine verify_both s tab (endorsed s (J:=J) (bk.wide s)) ?_ ?_ n
  · intro d e h ih x l
    exact goodB s bk ba h (((closed.entries _ _).mp l).2.2) ih
  intro d r e h ih side out choice
  rcases choice with ⟨u,rfl,x,m,rfl⟩|⟨_,l,rfl⟩
  · intro y v
    obtain ⟨_,_,_,p,q,g⟩ := v.fromA
    obtain rfl := p.unique (table_ceiling tab m h u) h.1
    have da := (h.2.2.1.chain h.2.2.2.1 h.right).up (Rules.Book.dom bk) ba
    refine (bk.entry s da).mpr ⟨g.template,?_⟩
    intro bad
    obtain ⟨w,z,c,l⟩ := g.direct q h
    have f := reduce d r w h u z c ih _ l g.labelled.2 bad
    have a₀ := transfer_bad s (head_pays h ih side) (head_low s _ _ _ _)
       (head_off _ _ _ _) (bk.wide s) (bk.prior s d) (g.compare q h) (o:=tag₂ A) f
    exact (saved closed m).2 (focus _ q g.labelled.1 a₀)
  exact goodB s bk ba h (((closed.entries _ _).mp l).2.2) ih

#print axioms joint
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
