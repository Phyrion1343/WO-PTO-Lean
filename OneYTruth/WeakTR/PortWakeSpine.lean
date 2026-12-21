import OneYTruth.WeakTR.PortExtendSpine

/-! §6.3. The answer reinstates the very same ordered triples with the same bottom edges. -/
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

variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

variable (raw : Frame d₀ p₃ W₂ l₃) (nap : Rest d₀ p₃ W₂ l₃ x k₀ z)
    (sc : SumScale x (slot A (length k₀)) g' d₀)
include raw nap sc

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Woken.matches (m : Offset g' i v) (n : i ≠ zero A) :
    ∃ j y, lookup p₁ i j ∧ Offset g' j y ∧ lookup p₃ v y ∧
      ∃ a, lookup l₁ i a ∧ lookup l₃ v a := by
  obtain ⟨j,q,rfl⟩ := (below_slot _ _ _).mp (sc.bound m).1
  have p : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact n rfl)
  obtain ⟨_,_,a,b,c,t⟩ := (nap.1.2.1.indexed (member_ord raw.tree.ord nap.1.1) sc
    (Nat.lt_succ_self _)).2 j p (Nat.le_of_lt_succ q)
  obtain rfl := sc.single a m
  exact ⟨_,_,wk.cfg.parent.get p q,b,c,_,wk.cfg.marks.get (Nat.zero_le _) q,t⟩
end

omit [Nonempty N] [Nonempty R] in
theorem Woken.matches_parent (m : Offset g' i v) :
    lookup p₃ v y ↔ (RootAt p₁ i ∧ lookup p₃ x y) ∨
      ∃ j, lookup p₁ i j ∧ Offset g' j y := by
  by_cases n : i = zero A
  · subst i
    obtain rfl := sc.single m (sc.first (wk.add.bound wk.first).1)
    have a : RootAt p₁ (zero A) := (wk.cfg.parent.preorder s).empty (wk.add.bound wk.first).1
    exact ⟨fun r => .inl ⟨a,r⟩,fun r =>
      (r.resolve_right (fun ⟨_,l,_⟩ => a _ l)).2⟩
  obtain ⟨_,_,q,t,p,_⟩ := wk.matches raw nap sc m n
  constructor
  · intro l
    obtain rfl := raw.tree.single p l
    exact .inr ⟨_,q,t⟩
  rintro (⟨r,_⟩|⟨_,a,b⟩)
  · exact (r _ q).elim
  obtain rfl := wk.cfg.parent.unique q a
  exact sc.single t b ▸ p

theorem Woken.spine (sp : Spine D d p₀ d₀ p₃) (at₀ : D u x) :
    Spine (AppendMap D u g g') d' p₂ d₀ p₃ := by
  refine extend_spine s sp at₀ wk.add sc (numeral_ord _ _) wk.src.tree
    (fun _ _ h => (wk.keep s).parent h) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ h => graft_parent s wk.add (numeral_ord _ _) wk.edges h)
    (fun _ _ _ h => wk.matches_parent s raw nap sc h)

#print axioms Woken.matches
#print axioms Woken.spine

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
