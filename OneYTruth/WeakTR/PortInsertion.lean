import OneYTruth.WeakTR.PortHostCall

/-! The unchanged prefix and a new common template, with no assignment of local colors to the template. -/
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

variable {l₄ : Obj A}

structure Insertion (d p f l u h m r q w t g e a b c : Obj A) : Prop where
  src : Frame d p f l
  tip : Bare d p l u
  look : lookup f u h
  tpl : Template m r q w t
  sc : SumScale u r g e
  ed : GraftEdges p q u g a
  lab : GraftData l t u g e c
  wd : GraftWords f w u g m h e b
  size : ∃ n, Word (zero A) n h ∧ Le m n


variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

theorem Insertion.tables : Tables d' p₂ W₀ l₂ := by
  obtain ⟨_,a,b⟩ := ins.size
  exact graft_tables s ins.src ins.tip.1.1 ins.tpl ins.sc ins.ed ins.lab ins.wd a b

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
theorem Insertion.old (p : mem i u) : mem i d := ins.src.tree.ord.1 _ ins.tip.1.1 _ p

theorem Insertion.new (p : mem i u) : mem i d' := ins.sc.start.down ins.sc.ord p

theorem Insertion.apply : Install p₀ f l₀ u m (Diagram r p₄ W₂ l₄) (Diagram d' p₂ W₀ l₂) :=
  ⟨_,_,_,_,_,_,_,_,_,_,rfl,ins.tpl,scale_iff.mpr ins.sc,ins.look,rfl,ins.ed,ins.lab,ins.wd⟩
end

omit [Nonempty N] [Nonempty R] in
theorem Insertion.keep : Preserved p₀ f l₀ u p₂ W₀ l₂ :=
  graft_preserved s ins.sc ins.ed ins.lab ins.wd

omit [Nonempty N] [Nonempty R] in
theorem Insertion.parent (p : Offset g i v) : lookup p₂ v y ↔
    (RootAt p₄ i ∧ lookup p₀ u y) ∨ ∃ j, lookup p₄ i j ∧ Offset g j y :=
  graft_parent s ins.sc ins.tpl.2.2.1.tree.ord ins.ed p

omit [Nonempty N] [Nonempty R] in
theorem Insertion.label (p : Offset g i v) : lookup l₄ i y ↔ lookup l₂ v y :=
  graft_label s ins.sc ins.tpl.2.2.1.tree.ord ins.lab p

omit [Nonempty N] [Nonempty R] in
theorem Insertion.kind (p : Offset g i v) : Kind l₄ i y ↔ Kind l₂ v y := by
  unfold Kind
  simp_rw [ins.label s p]

omit [Nonempty N] [Nonempty R] in
theorem Insertion.bind (p : Offset g i v) (q : lookup W₀ v y) :
    ∃ z, lookup W₂ i z ∧ Bind (Offset g) m z h y :=
  GraftWords.at_offset s ins.sc ins.tpl.2.2.1.tree.ord ins.wd p q

#print axioms Insertion.tables
#print axioms Insertion.kind

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
