import OneYTruth.WeakTR.PortSceneCopy

/-! Well-formed order of targets for the entire output. Below the true payee, all targets remain unchanged even at a seam. -/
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

def Nonincreasing (f : Obj A) :=
  ∀ u i j x y, mem i j → Link f i u x → Link f j u y → Le y x

theorem Chains.nonincreasing (h : Chains f) (w : HasWords f d) (p : Earlier f d)
    (o : IsOrd d) : Nonincreasing f := by
  intro u i j x y l a b
  have r := h _ _ _ b i (a.pos w).1 l
  have t := p _ _ _ a
  have k : Internal (Link f i) d := fun _ _ m v => o.1 _ m _ (p _ _ _ v).2
  have n : u ≠ y := fun e => SetTree.irrefl _ (e ▸ (p _ _ _ b).2)
  have g := r.tail s k t.1 (link_low s _ _) (w.single i) a n
  exact g.le s k (o.1 _ t.1 _ t.2) (member_ord (member_ord o t.1) t.2)
    (fun _ _ _ v => (p _ _ _ v).2)

variable (p₀' : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
include p₀' r₀

variable (z₀ : Exact (ValueAt f g h t x u) e f')
include z₀

theorem Input.earlier : Earlier f' e := by
  intro v w i l
  obtain ⟨g',y,p⟩ := l
  have h₀ := p₀'.actual s r₀ z₀
  have z := h₀.repeated s
  have v₀ : Link f' i v w := ⟨_,y,p⟩
  have m := (z₀.get.mp y).1
  refine ⟨m,?_⟩
  obtain ⟨k,y,n,u₀,q⟩ := r₀.all s m
  by_cases b : y = x
  · subst y
    have fix (h : Link f i x w) : mem w v :=
      let t := (p₀'.prior _ _ _ h).2
      r₀.increasing s (r₀.fixed n t) q t
    rcases z.first _ n _ q with h|⟨k',m',s₀,_,w'⟩
    · exact fix ((h _ _).mp v₀)
    rcases (w' _ _).mp v₀ with ⟨_,_,_,l⟩|⟨_,p⟩
    · exact r₀.before s l q (.inr rfl) (.inl s₀.1)
    exact fix p
  obtain ⟨_,l,t⟩ := (z.same _ n _ _ u₀ b q _ _).mp v₀
  exact r₀.increasing s t q (p₀'.prior _ _ _ l).2

theorem Input.monotone : Nonincreasing f' :=
  (p₀'.preserves s r₀ z₀).nonincreasing s (p₀'.hasWords s r₀ z₀)
    (p₀'.earlier s r₀ z₀) (member_ord (omega_ord _) r₀.size)

omit z₀ r₀ in
theorem Input.realize (n : mem u (omega A)) (cl : SetTree.Closed scene)
    (nums : mem (omega A) scene) (v : mem f scene) :
    ∃ b g e h f', AddressMap x u a b g e h ∧ Exact (ValueAt f g h t x u) e f' ∧
      mem f' scene ∧ HasWords f' e ∧ Earlier f' e ∧ Chains f' ∧ Nonincreasing f' := by
  obtain ⟨_,_,_,c⟩ := layout s n p₀'.cuts.1 (p₀'.prior _ _ _ p₀'.pay).2
  obtain ⟨_,p⟩ := c.addresses s
  obtain ⟨_,l,q⟩ := p₀'.assemble s p
  exact ⟨_,_,_,_,_,p,q,p₀'.table_inside s cl nums p v l q,p₀'.hasWords s p q,
    p₀'.earlier s p q,p₀'.preserves s p q,p₀'.monotone s p q⟩

#print axioms Input.realize
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
