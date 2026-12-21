import OneYTruth.WeakTR.PortInsertionStaff

/-! Transfer of edge traces and stopping points along any unchanged initial interval. -/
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

structure Kept (d p f l u e q w t : Obj A) : Prop where
  src : Frame d p f l
  tgt : Frame e q w t
  old : mem u d
  new : Le u e
  same : Preserved p f l u q w t

variable (kp : Kept d p₀ f l₀ u d' p₂ W₀ l₂)
include kp

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Kept.link (n : mem y u) : Link W₀ j y x ↔ Link f j y x := by
  unfold Link
  simp_rw [kp.same.word n]

theorem Kept.place (n : mem y u) : HasPlace W₀ j y ↔ HasPlace f j y := by
  unfold HasPlace
  simp_rw [kp.same.word n]

theorem Kept.size (n : mem y u) : SizeAt W₀ y j ↔ SizeAt f y j := by
  unfold SizeAt
  simp_rw [kp.same.word n]

theorem Kept.height (n : mem y u) : HeightAt W₀ y j ↔ HeightAt f y j := by
  unfold HeightAt
  simp_rw [kp.size n]

theorem Kept.kind (n : mem y u) : Kind l₂ y j ↔ Kind l₀ y j := by
  unfold Kind
  simp_rw [kp.same.label n]

theorem Kept.ordinary (n : mem y u) : Ordinary l₂ y ↔ Ordinary l₀ y := by
  unfold Ordinary
  simp_rw [kp.kind n]

theorem Kept.older (n : mem y u) : mem y d := kp.src.tree.ord.1 _ kp.old _ n
theorem Kept.newer (n : mem y u) : mem y d' := kp.new.down kp.tgt.tree.ord n
theorem Kept.small₀ (j : Obj A) : Internal (Link f j) u :=
  fun _ _ a b => (kp.new.ord kp.tgt.tree.ord).1 _ a _ (kp.src.prior _ _ _ b).2
theorem Kept.small₁ (j : Obj A) : Internal (Link W₀ j) u :=
  fun _ _ a b => kp.small₀ _ _ _ a ((kp.link a).mp b)
end

theorem Kept.trace (n : mem y u) : Trace (Link W₀ j) y x ↔ Trace (Link f j) y x := by
  constructor
  · intro h
    exact h.induct s (S:=Trace (Link f j) y) (kp.small₁ j) n
      (fun z => trace_low s (link_low s _ _) (.const _ _) z) (.refl _ _)
      (fun _ _ a b q => q.trans (.edge ((kp.link a).mp b)))
  intro h
  exact h.induct s (S:=Trace (Link W₀ j) y) (kp.small₀ j) n
    (fun z => trace_low s (link_low s _ _) (.const _ _) z) (.refl _ _)
    (fun _ _ a b q => q.trans (.edge ((kp.link a).mpr b)))

theorem Kept.peak (n : mem y u) : Peak W₀ j y x ↔ Peak f j y x := by
  unfold Peak
  rw [← kp.trace s n]
  exact and_congr_right (fun h => kp.height (h.inside n (kp.small₁ j)))

theorem Kept.stop (n : mem y u) (q : LowStop f j y) : LowStop W₀ j y := by
  obtain ⟨_,t,h,m⟩ := q
  have tr := (kp.trace s n).mpr t
  have a := tr.inside n (kp.small₁ j)
  exact ⟨_,tr,fun _ x => h _ ((kp.link a).mp x),(kp.place a).mpr m⟩

#print axioms Kept.stop
#print axioms Kept.peak

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
