import OneYTruth.WeakTR.PortPacketStep

/-! The initial static shadow (5) consists of three S nodes, never of actual carriers. -/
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

noncomputable def solidAt (m : Obj A) (i : ℕ) :=
  pair (solid A) (if i = 2 then m else zero A)

structure Three (b m w g p f l : Obj A) : Prop where
  long : mem (tag₁ A) b
  price : IsOrd m
  root : StandardHead b w
  work : Uniform (zero A) b (Addr (zero A)) g
  parent : Edges 3 p
  words : Codes 0 3 (letter w g g) f
  marks : Codes 0 3 (solidAt m) l

def StaticStart (b m x : Obj A) :=
  ∃ w g p f l, x = Diagram (slot A 3) p f l ∧ Three b m w g p f l

theorem three (o : IsOrd b) (l : mem (tag₁ A) b) (q : IsOrd m) :
    ∃ x, StaticStart b m x := by
  have p := o.1 _ l _ (z_one A)
  obtain ⟨w,u⟩ := standard s o p
  obtain ⟨g,v⟩ := uniform o (.inl p) (Addr (zero A))
  obtain ⟨_,r⟩ := codes 1 (Packets.parent A) 3
  obtain ⟨_,t⟩ := codes 0 (letter w g g) 3
  obtain ⟨_,h⟩ := codes 0 (solidAt m) 3
  exact ⟨_,_,_,_,_,_,rfl,l,q,u,v,r,t,h⟩

variable (tr₀ : Three b m w g p₀ f l₀)
include tr₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Three.columns : Columns (slot A 3) f w b := by
  refine ⟨tr₀.words.total,tr₀.words.get (j:=0) le_rfl (by decide),⟨_,tr₀.root.locked.1⟩,tr₀.root.stop,?_⟩
  intro i z r n
  obtain ⟨j,_,_,rfl,rfl⟩ := tr₀.words.read.mp r
  have h : j ≠ 0 := by rintro rfl; exact n rfl
  simp only [letter,if_neg h,ite_self]
  exact ⟨_,tr₀.work,tr₀.work.1.finish.1 _ tr₀.long _ (z_one A),.inr rfl⟩

theorem Three.kind (n : mem i (slot A 3)) : Kind l₀ i (solid A) := by
  obtain ⟨j,l,rfl⟩ := (below_slot _ _ _).mp n
  exact ⟨_,tr₀.marks.get (Nat.zero_le _) l⟩

theorem Three.word (q : lookup f i v) : Word (zero A) b v := by
  obtain ⟨j,_,_,rfl,rfl⟩ := tr₀.words.read.mp q
  unfold letter
  split
  · exact tr₀.root.locked.1
  simp only [ite_self]
  exact tr₀.work.1

theorem Three.shallow : Prices.Shallow (slot A 3) p₀ := by
  intro i j k _ a q
  obtain ⟨r,n,m,rfl,rfl⟩ := tr₀.parent.read.mp a
  have e : r = 1 ∨ r = 2 := by omega
  obtain ⟨s,h,l,v,rfl⟩ := tr₀.parent.read.mp q
  rcases e with rfl|rfl
  · have eq := slot_inj (show slot A 0 = slot A s from v)
    omega
  have eq := slot_inj (show slot A 1 = slot A s from v)
  subst s
  rfl
end

omit [Nonempty N] [Nonempty R] in
theorem Three.frame : Frame (slot A 3) p₀ f l₀ := by
  refine make_frame s tr₀.parent tr₀.columns tr₀.work.1.finish tr₀.marks.total
    (.inr ⟨tr₀.kind (tr₀.words.total.domain tr₀.columns.root),_,tr₀.columns.root,tr₀.root.locked.1⟩) ?_
  intro i n
  obtain ⟨_,q⟩ := (tr₀.words.total.2 _ n).exists
  exact .inr (.inl ⟨tr₀.kind n,_,⟨_,q,tr₀.word q⟩,tr₀.long⟩)

#print axioms Three.frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
