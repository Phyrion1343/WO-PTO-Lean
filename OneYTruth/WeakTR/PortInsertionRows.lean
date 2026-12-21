import OneYTruth.WeakTR.PortKept

/-! Foreign installations cannot introduce a high cross-color edge (§4.2). -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

variable (call₀ : Ordinary l₀ u) (st : Staff k₀ d p₀ f l₀ reds)
    (cutr : Within reds u reds')
include call₀

variable (rows : LocalRows b d f l₀ homes reds) (cuth : Within homes u homes')
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (tgt : Frame d' p₂ W₀ l₂)
include tgt

omit call₀ [Nonempty N] [Nonempty R] in
theorem Insertion.kept : Kept d p₀ f l₀ u d' p₂ W₀ l₂ :=
  ⟨ins.src,tgt,ins.tip.1.1,ins.sc.start,ins.keep s⟩

include rows cuth cutr

theorem Insertion.localRows (low : mem u homes → mem m b) :
    LocalRows b d' W₀ l₂ homes' reds' := by
  have cut := ins.kept s tgt
  refine ⟨?_,?_,?_⟩
  · intro y h
    obtain ⟨r,n⟩ := (cutr _).mp h
    exact (cuth _).mpr ⟨rows.1 _ r,n⟩
  · intro y h
    obtain ⟨r,n⟩ := (cuth _).mp h
    obtain ⟨_,⟨k,⟨_,_,t,m,v⟩,l⟩,lo,hi⟩ := rows.2.1 _ r
    refine ⟨cut.newer n,⟨(cut.kind n).mpr k,⟨_,_,(cut.size n).mpr t,m,v⟩,?_⟩,
      fun _ g => cut.stop s n (lo _ g),?_⟩
    · intro j w z p q
      exact (l _ _ _ ((cut.same.word n).mp p) q).imp id (fun a => ⟨(cut.size n).mpr a.1,a.2⟩)
    intro j z p
    obtain ⟨x,a,xh,rd⟩ := hi _ z ((cut.place n).mp p)
    have e := (cut.peak s n).mpr a
    have m := e.1.inside n (cut.small₁ j)
    exact ⟨_,e,(cuth _).mpr ⟨xh,m⟩,fun q => (cutr _).mpr ⟨rd ((cutr _).mp q).1,m⟩⟩
  intro y x j q l k
  rcases (offset_suffix s ins.sc).cover _ (tgt.prior _ _ _ l).1 with n|⟨_,n⟩
  · rw [cuth.test n,cuth.test (cut.small₁ _ _ _ n l)]
    exact rows.2.2 _ _ _ ((cut.ordinary n).mp q) ((cut.link n).mp l) k
  refine iff_of_false (fun h => (offset_suffix s ins.sc).lower n ((cuth _).mp h).2) ?_
  intro hx
  obtain ⟨r,m⟩ := (cuth _).mp hx
  obtain ⟨p,j₀⟩ := ins.real_input s n l m
  have a := low ((rows.2.2 _ _ _ call₀ p k).mpr r)
  have ob := (rows.2.1 _ r).2.1.2.1
  obtain ⟨_,_,_,_,sum⟩ := ob
  exact k (j₀.up (sum.le.ord sum.ord) a)

#print axioms Insertion.localRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
