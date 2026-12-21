import OneYTruth.WeakTR.PortFeeBound

/-! Ordinary deletion and locked reset have the same surviving prefix. -/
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

def Within (a b c : Obj A) := ∀ v, mem v c ↔ mem v a ∧ mem v b

omit [Nonempty R] in
theorem within_columns (a b : Obj A) : ∃ c, Within a b c :=
  Wide.separate s (P:=fun v => mem v b)
    (fun v => Defined.arithmetic s (v.mem (.const _ _))) a

structure Prune (d p f l u m q w t : Obj A) : Prop where
  src : Frame d p f l
  tip : Bare d p l u
  ne : u ≠ zero A
  par : Exact (lookup p) u q
  wd : Exact (lookup f) u w
  lab : TrimLabels p l u m t
  tgt : Frame u q w t

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

include cut
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Prune.rewrite : Rewrite d p₀ l₀ u p₂ l₂ u :=
  .inl ⟨cut.tip.1,cut.ne,rfl,cut.par,_,cut.lab⟩

theorem Prune.old (h : mem i u) : mem i d := cut.src.tree.ord.1 _ cut.tip.1.1 _ h

theorem Prune.pos : mem (zero A) u := (at_zero cut.tgt.tree.ord).resolve_left (Ne.symm cut.ne)

theorem Prune.link (n : mem y u) : Link W₀ j y x ↔ Link f j y x := by
  unfold Link
  simp_rw [← cut.wd.before _ _ n]

theorem Prune.place (n : mem y u) : HasPlace W₀ j y ↔ HasPlace f j y := by
  unfold HasPlace
  simp_rw [← cut.wd.before _ _ n]

theorem Prune.size (n : mem y u) : SizeAt W₀ y j ↔ SizeAt f y j := by
  unfold SizeAt
  simp_rw [← cut.wd.before _ _ n]

theorem Prune.height (n : mem y u) : HeightAt W₀ y j ↔ HeightAt f y j := by
  unfold HeightAt
  simp_rw [cut.size n]

theorem Prune.ordinary (n : mem y u) : Ordinary l₂ y ↔ Ordinary l₀ y := by
  unfold Ordinary
  simp_rw [cut.lab.kind n]
end

theorem Prune.trace (n : mem y u) : Trace (Link W₀ j) y x ↔ Trace (Link f j) y x := by
  constructor
  · exact fun q => q.mono (by rintro _ _ ⟨_,p,w⟩; exact ⟨_,(cut.wd.get.mp p).2,w⟩)
  intro h
  have sub : Internal (Link f j) u :=
    fun _ _ a b => cut.tgt.tree.ord.1 _ a _ (cut.src.prior _ _ _ b).2
  exact h.induct s (S:=Trace (Link W₀ j) y) sub n
    (fun z => trace_low s (link_low s _ _) (.const _ _) z) (.refl _ _)
    (fun _ _ a b q => q.trans (.edge ((cut.link a).mpr b)))

theorem Prune.peak (n : mem y u) : Peak W₀ j y x ↔ Peak f j y x := by
  unfold Peak
  rw [← cut.trace s n]
  exact and_congr_right (fun h => cut.height (h.inside n (cut.tgt.inside j)))

theorem Prune.stop (n : mem y u) (q : LowStop f j y) : LowStop W₀ j y := by
  obtain ⟨_,t,h,m⟩ := q
  have tr := (cut.trace s n).mpr t
  have a := tr.inside n (cut.tgt.inside j)
  exact ⟨_,tr,fun _ x => h _ ((cut.link a).mp x),(cut.place a).mpr m⟩

#print axioms Prune.stop
#print axioms Prune.peak

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
