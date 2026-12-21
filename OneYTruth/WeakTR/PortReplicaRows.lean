import OneYTruth.WeakTR.PortDivideSets

/-! Lengths and row chains under a replica, including the absence of a real address at its endpoint. -/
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

open Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (tgt : Frame d' p₂ W₀ l₂)
    (rp : Replica D d p₀ f l₀ d' p₂ W₀ l₂)
include src tgt rp

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Replica.kinds (p : D y v) : Kind l₂ v a ↔ Kind l₀ y a := by
  obtain ⟨_,k,z⟩ := src.mark (rp.ends p).1
  have n := rp.kind p (show Kind l₀ y k from ⟨_,z⟩)
  exact ⟨fun q => n.unique tgt.data.single q ▸ (show Kind l₀ y k from ⟨_,z⟩),rp.kind p⟩

theorem Replica.ordinary (p : D y v) : Ordinary l₂ v ↔ Ordinary l₀ y :=
  or_congr (rp.kinds src tgt p) (rp.kinds src tgt p)

theorem Replica.sizes (p : D y v) : SizeAt W₀ v a ↔ SizeAt f y a := by
  obtain ⟨_,z,_⟩ := (src.points _ (rp.ends p).1).positive
  exact ⟨fun q => (rp.size p z).unique tgt.words q ▸ z,rp.size p⟩

theorem Replica.places (p : D y v) : HasPlace W₀ i v ↔ HasPlace f i y := by
  constructor
  · rintro ⟨_,_,l,_,_,h⟩
    obtain ⟨_,_,w⟩ := tgt.words.2 _ _ l
    exact SizeAt.place ((rp.sizes src tgt p).mp ⟨_,l,w⟩) (w.span h)
  rintro ⟨_,_,l,_,_,h⟩
  obtain ⟨_,_,w⟩ := src.words.2 _ _ l
  exact SizeAt.place (rp.size p ⟨_,l,w⟩) (w.span h)
end

omit tgt in
theorem Replica.row_path (p : D y v) (q : D z w) (t : Trace (Link f i) y z) :
    Trace (Link W₀ i) v w := by
  refine t.lift s (src.inside i) (rp.ends p).1 (link_low s _ _) rp.low (link_low s _ _)
    rp.single p q ?_
  intro _ _ _ _ h _ _ a
  obtain ⟨_,b,_⟩ := rp.back a (src.prior _ _ _ h).2
  exact ⟨_,b,.edge ((rp.mirror a).mpr ⟨_,h,b⟩)⟩

omit tgt in
theorem Replica.peak (p : D y v) (q : D z w) (t : Peak f i y z) : Peak W₀ i v w := by
  obtain ⟨tr,o,_,l,r⟩ := t
  exact ⟨rp.row_path s src p q tr,o,_,rp.size q l,r⟩

theorem Replica.stop (p : D y v) (t : LowStop f i y) : LowStop W₀ i v := by
  obtain ⟨z,tr,no,h⟩ := t
  have m := (rp.ends p).1
  have e := tr.le s (src.inside i) m (member_ord src.tree.ord m) (fun _ _ _ l => (src.prior _ _ _ l).2)
  obtain ⟨_,q⟩ : ∃ w, D z w := by
    rcases e with e|rfl
    · obtain ⟨_,u,_⟩ := rp.back p e
      exact ⟨_,u⟩
    exact ⟨_,p⟩
  refine ⟨_,rp.row_path s src p q tr,?_,(rp.places src tgt q).mpr h⟩
  intro j r
  obtain ⟨_,l,_⟩ := (rp.mirror q).mp r
  exact no _ l

#print axioms Replica.stop
#print axioms Replica.peak

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
