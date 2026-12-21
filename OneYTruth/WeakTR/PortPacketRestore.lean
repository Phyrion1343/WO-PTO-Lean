import OneYTruth.WeakTR.PortPacketRecover

/-! When the waiting groups are all that remains, the original owner gives exactly V(A,k). -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Rest.as_start (nap : Rest d p₀ f l₀ (zero A) k₀ z) (n : Register.Later z d)
    (src : Frame d p₀ f l₀) (root : Kind l₀ (zero A) (normal A))
    (u : lookup f (zero A) w) (h : StandardHead b w) (pos : mem (zero A) b)
    (m₀ : MarkAt l₀ (zero A) m) :
    ∃ t, Start k₀ b w (Diagram d p₀ f t) ∧ RootChange t l₀ d m := by
  have e := nap.1.2.1.parents n src
  obtain ⟨rfl,old⟩ := nap.1.2.1.locate (member_ord src.tree.ord n.1)
  have eq := later_same n (slot_next A _) src.tree.ord (numeral_ord _ _)
  change d = slot A (length k₀) at eq
  subst d
  obtain ⟨c,o,l⟩ := ordinal_next h.locked.1.finish
  have next : Register.Later b c := ⟨l.1,l.2⟩
  have ht : HeightAt f (zero A) c := ⟨o,_,⟨_,u,h.locked.1⟩,next⟩
  obtain ⟨g,a⟩ := uniform o (.inl (o.1 _ l.1 _ pos)) (Addr (zero A))
  obtain ⟨t,b'⟩ := uniform (numeral_ord A (A.raw.S A.raw.zero)) (.inl (z_one A)) (Addr (zero A))
  obtain ⟨l₁,r⟩ := codes 0 (data A) (length k₀)
  have table₀ : Codes 0 (length k₀) (letter w g t) f := by
    apply Codes.of_values src.full
    intro i p
    by_cases zz : i = 0
    · subst i
      exact u
    have ip : 0 < i := by omega
    have hi := Nat.le_of_lt_succ p
    have y : Span (zero A) (slot A (3*k₀)) (slot A i) :=
      ⟨(slot_lt A 0 i).mpr ip,(Local.Diagram.slot_le _ _ _).mpr hi⟩
    obtain ⟨_,v⟩ := src.word ((slot_lt _ _ _).mpr p)
    have r₀ := (old _ ip hi).2
    rw [letter,if_neg zz]
    simp only [data,role,if_neg zz] at r₀
    split
    · rename_i f₀
      simp only [if_neg (show i % 3 ≠ 1 by omega),if_neg (show i % 3 ≠ 2 by omega)] at r₀
      exact whole_unique (nap.exit src y ⟨_,r₀⟩ v) b' ▸ v
    have k : Chip l₀ (slot A i) := by
      by_cases a₀ : i % 3 = 1
      · rw [if_pos a₀] at r₀
        exact .inl ⟨_,r₀⟩
      rw [if_neg a₀,if_pos (show i % 3 = 2 by omega)] at r₀
      exact .inr ⟨_,r₀⟩
    exact whole_unique (nap.chip src y k ht v) a ▸ v
  have cfg : Formed k₀ b c w g t p₀ f l₁ :=
    ⟨pos,o,next,h.locked.1,h.stop,a,b',e,table₀,r⟩
  have other (i j) (x : mem i (slot A (length k₀))) (y : i ≠ zero A) :
      lookup l₁ i j ↔ lookup l₀ i j := by
    obtain ⟨a,t,rfl⟩ := (below_slot _ _ _).mp x
    have z : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact y rfl)
    have r' := r.get (Nat.zero_le _) t
    have b₀ := (old _ z (Nat.le_of_lt_succ t)).2
    exact ⟨fun q => r.unique r' q ▸ b₀,fun q => src.data.single b₀ q ▸ r'⟩
  refine ⟨_,⟨_,_,_,_,_,_,rfl,cfg⟩,m₀,?_,other⟩
  intro i v n
  by_cases h : i = zero A
  · subst i
    exact ⟨fun a => Kind.unique r.unique cfg.normal a ▸ root,
      fun a => Kind.unique src.data.single root a ▸ cfg.normal⟩
  exact exists_congr fun _ => other _ _ n h
end

#print axioms Rest.as_start

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
