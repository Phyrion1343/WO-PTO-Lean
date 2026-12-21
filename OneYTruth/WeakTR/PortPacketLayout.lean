import OneYTruth.WeakTR.PortPacketWords

/-! The word and label tables of V(A,k); length and capacity are distinguished. -/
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

noncomputable def letter (w g t : Obj A) (i : ℕ) :=
  if i = 0 then w else if i % 3 = 0 then t else g

noncomputable def role (A : Numbers B) (i : ℕ) :=
  if i = 0 then normal A else if i % 3 = 1 then chipF A else
  if i % 3 = 2 then chipG A else exitT A

noncomputable def data (A : Numbers B) (i : ℕ) := pair (role A i) (zero A)
def length (k : ℕ) := 3*k+1

structure Formed (k : ℕ) (b c w g t p f l : Obj A) : Prop where
  pos : mem (zero A) b
  high : IsOrd c
  next : Register.Later b c
  word : Word (zero A) b w
  stop : NoReal w
  chips : Uniform (zero A) c (Addr (zero A)) g
  tip : Uniform (zero A) (tag₁ A) (Addr (zero A)) t
  parent : Edges (length k) p
  words : Codes 0 (length k) (letter w g t) f
  marks : Codes 0 (length k) (data A) l

variable (cfg : Formed k₀ b c w g t p₀ f l₀)
include cfg

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.root : lookup f (zero A) w := cfg.words.get (j:=0) le_rfl (Nat.succ_pos _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.height : HeightAt f (zero A) c :=
  ⟨cfg.high,_,⟨_,cfg.root,cfg.word⟩,cfg.next⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.normal : Kind l₀ (zero A) (normal A) :=
  ⟨_,cfg.marks.get (j:=0) le_rfl (Nat.succ_pos _)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.empty (n : mem i (slot A (length k₀))) : MarkAt l₀ i (zero A) := by
  obtain ⟨j,h,rfl⟩ := (below_slot _ _ _).mp n
  exact ⟨_,cfg.marks.get (Nat.zero_le _) h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.ordMarks : OrdMarks (slot A (length k₀)) l₀ := by
  intro _ _ n r
  obtain rfl := MarkAt.unique cfg.marks.unique r (cfg.empty n)
  exact zero_ord _

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.columns : Columns (slot A (length k₀)) f w c := by
  refine ⟨cfg.words.total,cfg.root,⟨_,cfg.word⟩,cfg.stop,?_⟩
  intro i v q h
  obtain ⟨j,_,_,rfl,rfl⟩ := cfg.words.read.mp q
  have z : j ≠ 0 := by rintro rfl; exact h rfl
  have pc := cfg.high.1 _ cfg.next.1 _ cfg.pos
  rw [letter,if_neg z]
  split
  · exact ⟨_,cfg.tip,z_one _,first_le cfg.high pc⟩
  exact ⟨_,cfg.chips,pc,.inr rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.chip {i : ℕ} (n : i < length k₀) (h : i % 3 ≠ 0) :
    SizeAt f (slot A i) c ∧ Owned f (slot A i) (zero A) c := by
  have l := cfg.words.get (Nat.zero_le _) n
  rw [letter,if_neg (show i ≠ 0 by omega),if_neg h] at l
  exact ⟨⟨_,l,cfg.chips.1⟩,filled cfg.words.total l cfg.chips⟩

#print axioms Formed.columns

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
