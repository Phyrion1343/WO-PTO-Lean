import OneYTruth.WeakTR.PortSingleLive

/-! The actual suffix starts with the root 2 and the two chips 5, 8. The last chip may already have a tail. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
def FirstRange (A : Numbers B) (n : ℕ) (i x : Obj A) :=
  ∃ j : ℕ, j < n ∧ i = slot A j ∧ x = slot A (3+j)

omit [Nonempty N] [Nonempty R] in
theorem firstRange_low (A : Numbers B) (n : ℕ) : WRel (FirstRange A n) := by
  induction n with
  | zero =>
    intro X Γ p q u v
    refine (Defined.arithmetic s (u.eq u)).neg.congr ?_
    exact fun _ => ⟨fun h => (h rfl).elim,fun ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    intro X Γ p q u v
    refine ((ih u v).or ((Defined.arithmetic s (u.eq (.const _ (slot A n)))).and
      (Defined.arithmetic s (v.eq (.const _ (slot A (3+n))))))).congr ?_
    intro τ
    constructor
    · rintro (⟨j,t,l,r⟩|⟨l,r⟩)
      · exact ⟨j,by omega,l,r⟩
      exact ⟨n,by omega,l,r⟩
    rintro ⟨j,h,l,r⟩
    by_cases e : j = n
    · subst j
      exact .inr ⟨l,r⟩
    exact .inl ⟨j,by omega,l,r⟩


abbrev Initial (A : Numbers B) := FirstRange A 3

theorem remainder (h : IsOrd m) :
    ∃ w g t p f l, Remainder 0 (tag₁ A) (slot A 2) w g t m p f l ∧
      Frame (slot A 3) p f l := by
  obtain ⟨p,f,l,w,g,t,r,z⟩ := unit_packet s A 0
  have frm := z.frame s
  have br : Bare (slot A (length (0+1))) p l (slot A (tailSize 0)) := by
    have t : Register.Later (slot A (tailSize 0)) (slot A (length (0+1))) := slot_next A 3
    exact ⟨t,fun _ h => z.empty (h.inside t.1 frm.tree.inside)⟩
  obtain ⟨_,⟨_,_,_,rfl,a,b,c⟩,k⟩ := frm.delta s br.1.1 m
  have tgt := Framed.unpack.mp k
  exact ⟨_,_,_,_,_,_,⟨r,z.pos,z.high,z.next,h,z.chips,z.tip,z.parent.take a (by decide),
    z.words.take b (by decide),z.after frm br (.inr c) tgt.data⟩,tgt⟩

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

omit s [Nonempty R] [Nonempty O] in
theorem initial_bottom (p : PairState ht₀ M ι₀ K m)
    (ed : Packets.Edges 3 p₀) (v : Initial A i x) :
    Leg M ι₀ (zero A) x y ↔ ChildOf (Initial A) p₀ i y := by
  obtain ⟨j,t,rfl,rfl⟩ := v
  have build {z i x : Obj A} (u : Leg M ι₀ (zero A) x z)
      (b : ChildOf (Initial A) p₀ i z) :
      Leg M ι₀ (zero A) x y ↔ ChildOf (Initial A) p₀ i y := by
    constructor
    · intro l
      rwa [l.unique ht₀ u]
    intro a
    suffices e : y = z by rwa [e]
    rcases a with ⟨a,rfl⟩|⟨_,a,v⟩ <;> rcases b with ⟨b,rfl⟩|⟨_,b,q⟩
    · rfl
    · exact (a _ b).elim
    · exact (b _ a).elim
    obtain rfl := ed.unique a b
    obtain ⟨_,_,rfl,rfl⟩ := v
    obtain ⟨_,_,e,rfl⟩ := q
    obtain rfl := slot_inj e
    rfl
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · apply build p.1.2
    refine .inl ⟨?_,rfl⟩
    intro i l
    obtain ⟨_,a,_,q,_⟩ := ed.read.mp l
    have := slot_inj q
    omega
  · exact build p.2.1.1.2.1 (.inr ⟨_,ed.get (j:=1) (by decide) (by decide),0,by decide,rfl,rfl⟩)
  exact build p.2.1.2.2.1 (.inr ⟨_,ed.get (j:=2) (by decide) (by decide),1,by decide,rfl,rfl⟩)

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
