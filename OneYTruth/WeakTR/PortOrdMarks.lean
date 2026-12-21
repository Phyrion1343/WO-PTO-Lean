import OneYTruth.WeakTR.PortBillLow

/-! Preservation of the paper's ordinal tail labels, including nested template calls. -/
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
theorem Labelled.unpack : Labelled (Diagram d p₀ f l₀) ↔ OrdMarks d l₀ := by
  constructor
  · rintro ⟨_,_,_,_,h,m⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj h
    exact m
  exact fun q => ⟨_,_,_,_,rfl,q⟩

variable {o : Obj A}
variable (frm : Frame d p₀ f l₀) (lab : OrdMarks d l₀)
include lab

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Erase.labelled (u₀ : mem u d) (q : Erase p₀ f l₀ u z) (o : IsOrd d) :
    Labelled z := by
  obtain ⟨_,_,_,rfl,_,_,r⟩ := q
  apply Labelled.unpack.mpr
  rintro i m hi ⟨k,h⟩
  exact lab _ _ (o.1 _ u₀ _ hi) ⟨k,(r.get.mp h).2⟩

include frm
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OrdMarks.of_entry (q : lookup l₀ i (pair k m)) : IsOrd m :=
  lab _ _ (frm.data.domain q) ⟨k,q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Labels.ordMarks (q : Labels l₀ g e l₁) : OrdMarks e l₁ := by
  rintro i m _ ⟨k,h⟩
  obtain ⟨_,_,_,t⟩ := (q.get.mp h).2
  exact OrdMarks.of_entry frm lab t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Delta.labelled (o : IsOrd m) (q : Delta p₀ f l₀ u m z) :
    Labelled z := by
  obtain ⟨_,_,_,rfl,_,_,v⟩ := q
  apply Labelled.unpack.mpr
  rintro i b _ ⟨k,h⟩
  obtain ⟨_,_,r,⟨_,e⟩|⟨_,e⟩⟩ := (v.get.mp h).2
  · exact (pair_split e).2.symm ▸ o
  exact (pair_split e).2.symm ▸ OrdMarks.of_entry frm lab r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Divide.labelled (q : Divide d p₀ f l₀ x m a z) : Labelled z := by
  obtain ⟨h,_,_,_,_,_,_,_,rfl,_,_,_,_,v⟩ := q
  apply Labelled.unpack.mpr
  rintro i b _ ⟨k,l⟩
  obtain ⟨_,_,_,_,_,r,⟨_,e⟩|⟨_,_,n,e⟩⟩ := v _ _ l
  · exact (pair_split e).2.symm ▸ OrdMarks.of_entry frm lab r
  exact (pair_split e).2.symm ▸ member_ord (lab _ _ (h.inside frm) h.2.1) n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Install.labelled (q : Install p₀ f l₀ u a y z) : Labelled z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,h,_,_,rfl,_,v,_⟩ := q
  apply Labelled.unpack.mpr
  rintro i m _ ⟨k,l⟩
  rcases (v.get.mp l).2 with ⟨_,w⟩|⟨_,_,w⟩
  · exact OrdMarks.of_entry frm lab w
  exact h.ordMarks _ _ (h.2.2.1.data.domain w) ⟨_,w⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Turn.labelled (q : Turn J o a d p₀ f l₀ z) : Labelled z := by
  rcases q with ⟨_,_,_,_,v⟩|⟨u,h,_,v|⟨_,_,_,_,_,_,_,_,_,v⟩⟩
  · exact v.labelled frm lab
  · rcases v with v|⟨_,_,_,_,_,_,_,_,_,v⟩|
      ⟨_,_,_,_,_,v⟩|⟨_,_,k,v⟩
    · exact v.labelled lab h.1.1 frm.tree.ord
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_,_,r⟩ := v
      exact Labelled.unpack.mpr (Labels.ordMarks frm lab r)
    · obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,r⟩ := v
      exact Labelled.unpack.mpr (Labels.ordMarks frm lab r)
    exact v.labelled frm lab k
  exact v.labelled frm lab

omit frm lab s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RunMove.labelled (p : Labelled x) (q : RunMove J o a x z) : Labelled z := by
  obtain ⟨_,_,_,_,rfl,t⟩ := p
  obtain ⟨_,h,v⟩ := RunMove.unpack.mp q
  exact v.labelled h t

#print axioms RunMove.labelled
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
