import OneYTruth.WeakTR.PortPacketSingle

/-! Completing a single mark descent at a sleeping root. -/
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

theorem RootChange.same (p : RootChange l₀ l₁ d (zero A)) (n : mem (zero A) d)
    (l : Total l₀ d) (r : Total l₁ d) (m : MarkAt l₀ (zero A) (zero A)) : l₀ = l₁ := by
  refine total_same l r ?_
  intro i j a v
  by_cases h : i = zero A
  · subst i
    obtain ⟨k,u⟩ := m
    obtain rfl := l.single v u
    obtain ⟨k',t⟩ := p.1
    have eq := Kind.unique r.single ((p.2.1 _ _ n).mp (show Kind l₀ _ k from ⟨_,u⟩))
      (show Kind l₁ _ k' from ⟨_,t⟩)
    exact eq.symm ▸ t
  exact (p.2.2 _ _ a h).mp v

theorem RootChange.merge (p : RootChange l₀ l₁ d m) (q : RootChange l₁ l₂ d j) :
    RootChange l₀ l₂ d j :=
  ⟨q.1,fun _ _ a => (p.2.1 _ _ a).trans (q.2.1 _ _ a),
    fun _ _ a h => (p.2.2 _ _ a h).trans (q.2.2 _ _ a h)⟩

theorem Formed.only_root (cfg : Formed k₀ b c w g t p₀ f l₀)
    (r : RootChange l₀ l₁ (slot A (length k₀)) m)
    (o : IsOrd m) (ne : m ≠ zero A) (src : Frame (slot A (length k₀)) p₀ f l₁)
    (u : Turn J (tag₁ A) b (slot A (length k₀)) p₀ f l₁ y) :
    Divide (slot A (length k₀)) p₀ f l₁ (zero A) m (zero A) y := by
  have pos := (at_zero o).resolve_left (Ne.symm ne)
  rcases u with ⟨x,q,a,h,ex,l⟩|⟨_,tip,_⟩
  · have eq : x = zero A := by
      by_contra n
      have k := ex.2.2.2 _ (cfg.parent.trace (ex.inside src)) (Ne.symm n)
      exact ne (MarkAt.unique src.data.single r.1 k)
    subst x
    obtain rfl := MarkAt.unique src.data.single ex.2.1 r.1
    obtain rfl := h ⟨rfl,rfl⟩
    exact ⟨ex,l⟩
  exact (ne (MarkAt.unique src.data.single r.1 (tip.2 _ (cfg.parent.trace tip.1.1)))).elim
end

theorem rootChange_low (l₀ : Shown B Γ p) (t₀ : Shown B Γ q) (d₀ : Shown B Γ l) (m₀ : Shown B Γ α) :
    Defined B Γ (fun τ => RootChange (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (markAt_def s t₀ (Expr.const _ (zero A)) m₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
        (Defined.iff (kind_def s (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
          (kind_def s (t₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (Defined.arithmetic s ((h3.comp (m4.ground B)).mem (d₀.comp ((m3.trans m4).ground B))))
        (Defined.imp ((Defined.arithmetic s ((h3.comp (m4.ground B)).eq (Expr.const _ (zero A))))).neg
        (Defined.iff (Defined.arithmetic s ((l₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4))
          (Defined.arithmetic s ((t₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4))))))))


#print axioms Formed.only_root

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
