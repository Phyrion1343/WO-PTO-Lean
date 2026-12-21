import OneYTruth.WeakTR.PortOuter

/-! §3.1. First discharge the pure star words of type B, including those used outside the root of a type A diagram. -/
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

/- When the R interval is empty, every call is another pure star
call. This subinduction does not depend on type A. -/
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem stars_step (w₀ : WordAt b d d e) (p : Slice d d e m v j)
    (a₀ : Archive b good lib t) (z : lookup t (triple m v j) out) :
    ∃ k x, lookup lib k x ∧ out = replyB m k x ∧ Answer b d d e m m k := by
  have o := p.word w₀
  have eq : v = m := by
    rcases p.2.2.2 with ⟨_,u⟩|⟨h,_,u⟩|⟨h,_⟩
    · exact u
    · exact u.trans (p.1.same h o.left)
    exact (opposite o.left (h.chain p.1 o.left) p.2.1).elim
  subst v
  obtain ⟨_,_,q⟩ := query_iff.mp ((a₀.exact _ _).mp z)
  rcases q with ⟨i,k,r,x,h,l,c,y,u⟩|⟨g,_⟩
  · have g : r = m := by
      rcases c with ⟨_,a⟩|⟨_,_,a⟩|⟨a,t₀⟩
      · exact a
      · exact a
      exact t₀.trans (a.same h o.left)
    subst r
    exact ⟨_,_,y,u,p.1,j,i,p.2.2.1,.inl ⟨p.1.up o.right i,h,l,.inl ⟨p.1,rfl⟩⟩⟩
  exact (SetTree.irrefl _ (g ▸ p.2.1)).elim

def Stars (J : Class₂ A) (lib t x : Obj A) :=
  ∀ m k, x = triple m m k → ∀ y, lookup lib k y → J m (installed t (replyB m k y))

theorem stars_low (p : WRel J) (lib t : Obj A) : Wide (Stars J lib t) := by
  intro X Γ x h
  refine allObj s ?_
  intro Y Δ π u m v
  refine allObj s ?_
  intro Z Θ ρ l k w
  let a := v.comp (l.ground B)
  refine (Defined.arithmetic s ((h.comp ((u.trans l).ground B)).eq
    (a.pair (a.pair w)))).imp (allObj s ?_)
  intro W Λ τ r y z
  let g := r.ground B
  let i := a.comp g
  let j := w.comp g
  exact (Defined.arithmetic s ((Expr.const _ lib).entry j z)).imp
    (p i ((Expr.const _ t).pair ((Expr.const _ (tag₁ A)).pair (i.pair (j.pair z)))))

theorem stars (a₀ : Archive b good lib t) (p : WRel J)
    (step : ∀ d e, WordAt b d d e → Accepted J t d d e →
       ∀ y, lookup lib e y → J d (installed t (replyB d e y)))
    (w₀ : WordAt b d d e) : Accepted J t d d e := by
  have all (m k) (w : WordAt b m m k) : Stars J lib t (triple m m k) := by
    refine Seal.induction s (S:=Stars J lib t) b (stars_low s (J:=J) p lib t) ?_ _ _ _ w
    intro d r e h ih m k q y l
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj q
    apply step _ _ h _ y l
    intro m v j u out x
    obtain ⟨k,z,t₀,rfl,a⟩ := stars_step h u a₀ x
    exact ih _ _ _ a _ _ rfl z t₀
  intro m v j u out x
  obtain ⟨k,z,t₀,rfl,a⟩ := stars_step w₀ u a₀ x
  exact all _ _ (w₀.reply a) _ _ rfl z t₀

#print axioms stars
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
