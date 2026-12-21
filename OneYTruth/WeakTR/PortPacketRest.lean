import OneYTruth.WeakTR.PortPacketSegment

/-! Every dormant word remains a single full segment to its own copied root. -/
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

variable {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Obj A}

def SleepWords (f r z : Obj A) :=
  ∀ i v, Span r z i → lookup f i v → Whole v r

def Rest (d p f l r : Obj A) (n : ℕ) (z : Obj A) :=
  Sleeping d p l r n z ∧ SleepWords f r z

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Remainder.rest (cfg : Remainder k₀ b c w g t m p₀ f l₀) :
    Rest (slot A (tailSize k₀)) p₀ f l₀ (zero A) k₀ (slot A (3*k₀)) := by
  refine ⟨cfg.sleep,?_⟩
  intro i v n p
  obtain ⟨j,_,_,rfl,rfl⟩ := cfg.words.read.mp p
  have nz := (slot_lt A 0 j).mp n.1
  rw [letter,if_neg (show j ≠ 0 by omega)]
  split
  · exact ⟨_,cfg.tip⟩
  exact ⟨_,cfg.chips⟩

theorem Rest.trim (nap : Rest d p₀ f l₀ r k₀ z) (src : Frame d p₀ f l₀)
    (n : mem z u) (m : mem u d)
    (q : Exact (lookup p₀) u p₁) (wd : Exact (lookup f) u f') (lab : TrimLabels p₀ l₀ u b l₁) :
    Rest u p₁ f' l₁ r k₀ z :=
  ⟨nap.1.trim src n m q lab,fun i v h k => nap.2 i v h (wd.get.mp k).2⟩

theorem Rest.install (nap : Rest d p₀ f l₀ r k₀ z) (src : Frame d p₀ f l₀)
    (n : mem z u) (m : mem u d) (scale : SumScale u d' g e)
    (q : GraftEdges p₀ p₂ u g p₁) (lab : GraftData l₀ l₂ u g e l₁)
    (wd : GraftWords f w u g a h e f') : Rest e p₁ f' l₁ r k₀ z := by
  refine ⟨nap.1.install src n m scale q lab,?_⟩
  intro i v k t
  rcases ((Exact.get wd).mp t).2 with ⟨_,l⟩|⟨_,_,p,_⟩
  · exact nap.2 i v k l
  exact (opposite (member_ord scale.ord (scale.bound p).2.2) (scale.bound p).2.1
    (k.2.up (member_ord src.tree.ord m) n)).elim
end

variable (sm : AddressMap x u a b g e h) (cpy : SameCopy p₀ l₀ x u g h e p₁ l₁)
    (src : Frame d p₀ f l₀) (tgt : Frame e p₁ f' l₁)
    (wd : CopiedWords f l₀ x u g h e f')
include sm cpy src tgt wd

omit [Nonempty R] in
theorem copy_rest (nap : Rest d p₀ f l₀ r k₀ z) (cut : ¬Span r z x)
    (end₀ : mem z u) (limit : Le u d) (owner : Image g k r v)
    (seat : ∀ j, lookup p₀ u j → ¬Span r z j) :
    ∃ w, Image g k z w ∧ Rest e p₁ f' l₁ v k₀ w := by
  have oz := member_ord sm.ord end₀
  obtain ⟨w,t⟩ := later_tile s sm owner (nap.1.2.1.start oz) end₀
  refine ⟨_,t,maintain s sm cpy src nap.1 cut end₀ limit owner t seat,?_⟩
  have it := intact_copy s sm cpy src.data.single cut end₀ owner
  intro j y n p
  obtain ⟨i,l,q⟩ := it.interval oz nap.1.2.1 (.inr rfl) owner t
    (fun _ _ _ q r => sm.pos.domain.single q r)
    (member_ord tgt.tree.ord ((sm.pos.onto _).mpr ⟨_,owner⟩)) n
  obtain ⟨_,r⟩ := src.word (l.2.up src.tree.ord nap.1.1)
  exact one_segment s sm src tgt wd owner q (by rintro rfl; exact cut l) r (nap.2 _ _ l r) p

#print axioms copy_rest

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
