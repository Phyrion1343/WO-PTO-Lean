import OneYTruth.WeakTR.PortPacketExit

/-! Exactly the final g may acquire a mark after t is consumed. -/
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

def lastG (k : ℕ) := 3*k+2
def tailSize (k : ℕ) := 3*k+3

noncomputable def marked (k : ℕ) (m : Obj A) (i : ℕ) :=
  pair (role A i) (if i = lastG k then m else zero A)

structure Remainder (k : ℕ) (b c w g t m p f l : Obj A) : Prop where
  base : StandardHead b w
  pos : mem (zero A) b
  high : IsOrd c
  next : Register.Later b c
  price : IsOrd m
  chips : Uniform (zero A) c (Addr (zero A)) g
  tip : Uniform (zero A) (tag₁ A) (Addr (zero A)) t
  parent : Edges (tailSize k) p
  words : Codes 0 (tailSize k) (letter w g t) f
  marks : Codes 0 (tailSize k) (marked k m) l

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Codes.take {j : ℕ} (ct : Codes m'₀ k₀ U₀ f)
    (q : Exact (lookup f) (slot A j) f') (l : j ≤ k₀) : Codes m'₀ j U₀ f' := by
  intro z
  rw [q]
  constructor
  · rintro ⟨_,_,rfl,n,p⟩
    obtain ⟨_,u,_,rfl,rfl⟩ := ct.read.mp p
    exact ⟨_,u,(slot_lt _ _ _).mp n,rfl⟩
  rintro ⟨i,u,v,rfl⟩
  exact ⟨_,_,rfl,(slot_lt _ _ _).mpr v,ct.get u (by omega)⟩

theorem Codes.of_values (q : Total f (slot A k₀)) (h : ∀ i, i < k₀ → lookup f (slot A i) (U₀ i)) :
    Codes 0 k₀ U₀ f := by
  intro z
  constructor
  · intro u
    obtain ⟨_,_,rfl,n,p⟩ := (q.1 _).mp u
    obtain ⟨j,l,rfl⟩ := (below_slot _ _ _).mp n
    obtain rfl := q.single p (h j l)
    exact ⟨_,Nat.zero_le _,l,rfl⟩
  rintro ⟨_,_,l,rfl⟩
  exact SetTree.entry_iff.mp (h _ l)

variable (cfg : Formed (k₀+1) b c w g t p₀ f l₀)
include cfg

theorem Formed.tail_parent :
    lookup p₀ (slot A (tailSize k₀)) (slot A (lastG k₀)) := by
  have e := cfg.parent.get (show 1 ≤ tailSize k₀ by unfold tailSize; omega)
    (by unfold tailSize length; omega)
  rw [Packets.parent,if_neg (show tailSize k₀ % 3 ≠ 1 by unfold tailSize; omega)] at e
  exact e

theorem Formed.after (src : Frame (slot A (length (k₀+1))) p₀ f l₀)
    (u : Bare (slot A (length (k₀+1))) p₀ l₀ (slot A (tailSize k₀)))
    (q : TrimLabels p₀ l₀ (slot A (tailSize k₀)) m l₁)
    (full₁ : Total l₁ (slot A (tailSize k₀))) :
    Codes 0 (tailSize k₀) (marked k₀ m) l₁ := by
  apply Codes.of_values full₁
  intro i l
  have h := cfg.marks.get (Nat.zero_le i) (by unfold tailSize at l; unfold length; omega)
  have n := (slot_lt A _ _).mpr l
  rw [marked]
  split
  · rename_i e
    subst i
    obtain ⟨_,r⟩ := (q.kind n).mp (show Kind l₀ _ (role A (lastG k₀)) from ⟨_,h⟩)
    obtain ⟨_,v⟩ := q.reset src u cfg.tail_parent
    obtain ⟨rfl,rfl⟩ := pair_split (full₁.single r v)
    exact r
  rename_i ne
  exact (q.keep src n (fun p => ne (slot_inj (src.tree.single p cfg.tail_parent)))).mpr h
end

#print axioms Formed.after

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
