import OneYTruth.WeakTR.PortSeparateAct

/-! A nonempty final summand takes the entire move. A split cannot have its exposed ancestor across a summand boundary. -/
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

variable {l₀' : Obj A}
variable (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (left : Frame u p₄ W₂ l₀') (lim : Le u e)
    (orig : Preserved p₄ W₂ l₀' u p₁ f' l₁)
include sep src raw left lim orig

omit src raw lim orig in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Separate.tip (n : mem (zero A) d) (b : Register.Later z e) : ∃ i, D i z := by
  obtain ⟨_,q⟩ := sep.spine.all _ n
  refine (sep.suffix.cover z b.1).resolve_left (fun k => sep.suffix.lower q ?_)
  exact Le.up (b.2 _ (sep.spine.ends q).2) left.tree.ord k

theorem Separate.step {o : Obj A} (free₀ : o ≠ tag₁ A)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (n : mem (zero A) d) (q : RunMove J o a (Diagram e p₁ f' l₁) y) :
    RightStep (RunMove J o a) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  obtain ⟨out₀,_,t⟩ := RunMove.unpack.mp q
  rcases t with ⟨x',_,_,_,q⟩|⟨z,b,_,r⟩
  · obtain ⟨z,k,h⟩ := q.1.1
    obtain ⟨_,p⟩ := sep.tip left n k
    obtain ⟨_,r,_⟩ := sep.spine.ancestor s src.tree raw.tree p h
    exact sep.divide s src raw left lim orig free₀ cl nums r q J a
  obtain ⟨_,p⟩ := sep.tip left n b.1
  rcases r with (r|r|⟨_,_,r⟩|⟨v,_,m,r⟩)|r
  · exact sep.delete s src raw left lim orig p b free₀ r J a
  · exact sep.real s src raw left orig p b free₀ cl nums r J a
  · exact sep.heat s src raw left orig p b free₀ cl nums r out₀ J a
  · exact sep.reset s src raw left lim orig p b free₀ r m
      (v.resolve_right (fun k => free₀ k.1)).2 J a
  exact sep.act s src raw left orig p b free₀ cl nums r out₀

#print axioms Separate.step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
