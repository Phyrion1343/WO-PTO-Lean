import OneYTruth.WeakTR.PortPacketStatic

/-! Apply §3 to the actual shadow, retaining the arbitrary mark of g. -/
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

variable (tr₀ : Three b m w g p₀ f l₀)
include tr₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Three.real (h : lookup f i v) (n : i ≠ zero A) : AllRoot v := by
  obtain ⟨_,u,_⟩ := tr₀.columns.rest _ _ h n
  exact fun _ _ l => uniform_letter u l

theorem Three.calm : CalmState (Diagram (slot A 3) p₀ f l₀) := by
  refine CalmState.unpack.mpr ⟨?_,fun _ _ h n => tr₀.real h n⟩
  intro k
  exact tag₀₁ A (pair_split
    (k.unique tr₀.marks.unique (tr₀.kind (tr₀.words.total.domain tr₀.columns.root)))).2

theorem Three.based : Based (Diagram (slot A 3) p₀ f l₀) := by
  apply Based.at_diagram.mpr
  intro i z r
  by_cases n : i = zero A
  · subst i
    obtain rfl := tr₀.words.unique r tr₀.columns.root
    exact tr₀.root.based
  intro a e k
  obtain ⟨_,l,_⟩ := tr₀.columns.rest _ _ r n
  exact (Outside.ne (.inr (.inl rfl)) _ (l.segment k).2.2).elim

theorem Three.labels : OrdMarks (slot A 3) l₀ := by
  rintro i z _ ⟨_,h⟩
  obtain ⟨j,_,_,_,eq⟩ := tr₀.marks.read.mp h
  rw [(pair_split eq).2]
  split
  · exact tr₀.price
  exact zero_ord _
end

omit [Nonempty N] [Nonempty R] in
theorem Three.record : SimpleRecord b (Diagram (slot A 3) p₀ f l₀) := by
  refine ⟨tr₀.columns.saves tr₀.root.locked (tr₀.frame s) tr₀.parent.rooted,
    ⟨_,_,_,_,rfl,tr₀.labels⟩,⟨_,_,_,_,rfl,?_⟩,SimpleState.at_diagram.mpr ?_⟩
  · intro i v r
    apply Narrow.iff_letter.mpr
    rintro _ _ ⟨_,_,q⟩ _
    exact ((tr₀.word r).span q).2
  intro i v r
  by_cases h : i = zero A
  · subst i
    obtain rfl := tr₀.words.unique r tr₀.columns.root
    exact tr₀.root.simple
  exact fun _ _ p => .inl ⟨_,tr₀.real r h _ _ p⟩

omit tr₀ in
theorem static_start_good (bk : Directory s a J) (ba : mem b a) (st : StaticStart b m x) :
    ¬Bad (LockedPlay J b) x := by
  obtain ⟨_,_,_,_,_,rfl,r⟩ := st
  exact Prices.locked_good s bk ba ((Rules.Book.dom bk).1 _ ba _ r.long)
    (r.record s) r.based r.calm r.shallow

#print axioms static_start_good

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
