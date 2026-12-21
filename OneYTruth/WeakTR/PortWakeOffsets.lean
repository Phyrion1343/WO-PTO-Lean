import OneYTruth.WeakTR.PortWakeFrame

/-! §6.3. Compare consecutive columns of the raw sleeping suffix with their absolute template positions. -/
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

theorem offset_next (sc : SumScale u d g e) (p : Offset g i v) (q : Offset g j w)
    (n : Register.Later i j) : Register.Later v w := by
  have vw := (sc.less p q).mpr n.1
  refine ⟨vw,?_⟩
  intro y l
  have ow := member_ord sc.ord (sc.bound q).2.2
  rcases SetTree.Build.compare _ _ (member_ord ow l) (member_ord ow vw) with t|t|t
  · exact .inl t
  · exact .inr t
  obtain ⟨_,a⟩ := sc.onto _ (.inl ((sc.bound p).2.1.up (member_ord ow l) t))
    (sc.ord.1 _ (sc.bound q).2.2 _ l)
  rcases n.2 _ ((sc.less a q).mp l) with b|b
  · exact .inl ((sc.less a p).mpr b)
  obtain rfl := sc.single (b ▸ a) p
  exact (SetTree.irrefl _ t).elim

theorem offset_last (sc : SumScale u d g e) (p : Offset g i v)
    (n : Register.Later i d) : Register.Later v e := by
  refine ⟨(sc.bound p).2.2,?_⟩
  intro y l
  rcases SetTree.Build.compare _ _ (member_ord sc.ord l)
      (member_ord sc.ord (sc.bound p).2.2) with t|t|t
  · exact .inl t
  · exact .inr t
  obtain ⟨_,a⟩ := sc.onto _ (.inl ((sc.bound p).2.1.up (member_ord sc.ord l) t)) l
  rcases n.2 _ (sc.bound a).1 with b|b
  · exact .inl ((sc.less a p).mpr b)
  exact .inr (sc.single (b ▸ a) p)

theorem offset_step (sc : SumScale u (slot A m'₀) g e) {n : ℕ}
    (p : Offset g (slot A n) v) (lt : n+1 < m'₀)
    (o : IsOrd w) (h : Register.Later v w) : Offset g (slot A (n+1)) w := by
  obtain ⟨z,q⟩ := sc.total _ ((slot_lt _ _ _).mpr lt)
  have t := offset_next sc p q (slot_next A n)
  obtain rfl := later_same t h (member_ord sc.ord (sc.bound q).2.2) o
  exact q
end

#print axioms offset_step

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
