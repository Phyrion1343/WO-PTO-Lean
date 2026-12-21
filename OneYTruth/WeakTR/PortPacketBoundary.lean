import OneYTruth.WeakTR.PortPacketRestore

/-! The original root cannot reach the waking case on a bad path. -/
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

theorem Rest.no_root (bk : Directory s a J) (ba : mem b a) (locked : LockedAssertion s A k₀)
    (nap : Rest d p₀ f l₀ (zero A) k₀ z) (src : Frame d p₀ f l₀)
    (root : Kind l₀ (zero A) (normal A)) (u₀ : lookup f (zero A) w)
    (h₀ : StandardHead b w) (pos : mem (zero A) b) (ord : OrdMarks d l₀)
    (bad : Bad (LockedPlay J b) (Diagram d p₀ f l₀)) (last₀ : Register.Later z d) : False := by
  obtain ⟨_,m₀⟩ := src.mark (src.full.domain u₀)
  obtain ⟨_,⟨_,_,_,_,_,_,eq,cfg⟩,ch⟩ := nap.as_start last₀ src root u₀ h₀ pos m₀
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  exact sleeping_good s bk ba locked h₀ cfg ch (ord _ _ (src.full.domain u₀) m₀) bad

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Nap.to_owner (nap : Nap p₀ l₀ r k₀ z) : Trace (lookup p₀) z r := by
  cases k₀ with
  | zero =>
    change z = r at nap
    subst z
    exact .refl _ _
  | succ n =>
    obtain ⟨_,_,_,_,_,_,_,p,q,v,_⟩ := nap
    exact (Trace.edge v).trans ((Trace.edge q).trans (.edge p))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rest.at_tip (nap : Rest d p₀ f l₀ r k₀ z) (tip : Bare d p₀ l₀ u) :
    mem z u ∨ (z = u ∧ MarkAt l₀ r (zero A) ∧
      ∀ j, Trace (lookup p₀) r j → MarkAt l₀ j (zero A)) := by
  rcases tip.1.2 _ nap.1.1 with a|rfl
  · exact .inl a
  have t := nap.1.2.1.to_owner
  exact .inr ⟨rfl,tip.2 _ t,fun _ h => tip.2 _ (t.trans h)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rest.no_read (nap : Rest d p₀ f l₀ r k₀ z) (src : Frame d p₀ f l₀)
    (last₀ : Register.Later z d) (ord : Ordinary l₀ i) (hit : Link f j i r) : False := by
  have h := src.prior _ _ _ hit
  exact nap.1.off src ⟨h.2,last₀.2 _ h.1⟩ ord

#print axioms Rest.no_root
#print axioms Rest.no_read

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
