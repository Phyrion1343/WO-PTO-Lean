import OneYTruth.WeakTR.PortPacketPoints

/-! The star head occupies the original interval, including limit lengths. -/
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

def StandardHead (b w : Obj A) :=
  ∃ u v, Uniform (zero A) (tag₁ A) (head A) u ∧ Uniform (tag₁ A) b (star A) v ∧
    Join u v w ∧ Word (zero A) b w

variable (root₀ : StandardHead b w)
include root₀

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem StandardHead.locked : Locked b w := by
  obtain ⟨_,_,p,q,j,n⟩ := root₀
  exact ⟨n,⟨_,_,j.part.mpr (.inl (p.2 _ ⟨z_one _,.inr rfl⟩))⟩,
    fun i l => ⟨_,_,j.part.mpr (.inr (q.2 i l))⟩⟩

theorem StandardHead.simple : SimpleLetters w := by
  obtain ⟨_,_,p,q,j,_⟩ := root₀
  rintro i x ⟨_,_,r⟩
  rcases j.part.mp r with r|r
  · obtain ⟨rfl,rfl,rfl⟩ := p.segment r.1
    have h := Le.same (show Le i (tag₁ A) from r.2.2)
      (first_le (Le.ord r.2.2 p.1.finish) r.2.1) p.1.finish
    exact .inr (.inr (.inr ⟨h,rfl⟩))
  exact .inr (.inr (.inl (q.segment r.1).2.2))

theorem StandardHead.stop : NoReal w := by
  obtain ⟨_,_,p,q,j,_⟩ := root₀
  rintro i y ⟨_,_,r⟩
  rcases j.part.mp r with r|r
  · exact tag₀₂ A (pair_split (p.segment r.1).2.2).1
  exact tag₀₂ A (pair_split (q.segment r.1).2.2).1

theorem StandardHead.based : StarBase w := by
  obtain ⟨_,_,p,q,j,_⟩ := root₀
  intro a b h
  rcases (j _).mp h with r|r
  · exact (tag₁₂ A (pair_split (p.segment r).2.2).2).elim
  exact .inl (q.segment r).1
end

omit root₀ in
theorem standard (o : IsOrd b) (u : mem (zero A) b) : ∃ w, StandardHead b w := by
  obtain ⟨_,p⟩ := uniform (numeral_ord A (A.raw.S A.raw.zero)) (.inl (z_one A)) (head A)
  obtain ⟨_,q⟩ := uniform o (first_le o u) (star A)
  obtain ⟨_,l,j⟩ := join s p.1 q.1
  exact ⟨_,_,_,p,q,j,l⟩

omit root₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.saves (cl : Columns d f w c) (p : Locked b w)
    (frm : Frame d p₀ f l₀) (r : Rooted (lookup p₀) d) :
    Saves b (Diagram d p₀ f l₀) := by
  refine ⟨_,_,_,_,_,rfl,frm,cl.root,p,?_,fun _ => cl.first⟩
  intro i n h
  by_contra u
  obtain ⟨_,k⟩ := r i n u
  exact h _ k

#print axioms standard

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
