import OneYTruth.WeakTR.PortMarked

/-! The read comparison of §3.1 uses only the chosen endpoint J. The new arity is the surviving left boundary of the particular segment, even when some retained positions are formal. -/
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

def Paid (J : Class₂ A) (f j m z : Obj A) := Read f j m z ∨ External J f j m z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.paid (c : Facing (Change b t d r e) f g) (w : WordAt b d r e)
    (p : Word (zero A) a f) (q : Word (zero A) a g)
    (h : Initial g) (v : UnsealedFirst g)
    (x₀ : Accepted J t d r e) (y₀ : ∀ m, InPort m b → Accepted J t m m b)
    (l : Paid J g j m z) : Paid J f j m z := by
  rcases l with r|r
  · obtain ⟨k,u,v',i,out,o,i₀,y,h₀⟩ := r
    rcases c _ _ _ o.1 with l|l
    · exact .inl ⟨_,_,_,_,_,⟨l,o.2⟩,i₀,y,h₀⟩
    have n : Marked b t d _ e f m k (privateName u v') := l
    have l' : Read g j m z := ⟨_,_,_,_,_,o,i₀,y,h₀⟩
    obtain ⟨_,m₀,mj,g₀⟩ := n.accepted w q v o l' x₀ y₀
    refine .inr ⟨n.letters o.2,m₀,mj,?_,g₀⟩
    intro j y z'
    exact h.private_bound q o j y ((c.address (change_off _ _ _ _ _) p q).mp z')
  exact .inr (c.external p q r)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.delta (c : Facing (Change b t d r e) f g)
    (p : Word (zero A) a f) (q : Word (zero A) a g)
    (h : ∀ i x, ¬ Address g i x) : ∀ i x, ¬ Address f i x :=
  fun _ _ u => h _ _ ((c.address (change_off _ _ _ _ _) p q).mp u)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.seam (c : Facing (Change b t d r e) f g)
    (p : Word (zero A) a f) (q : Word (zero A) a g) :
    (∀ i, Span m j i → Address f i x) ↔ (∀ i, Span m j i → Address g i x) :=
  forall_congr' fun _ => imp_congr_right fun _ => c.address (change_off _ _ _ _ _) p q

/-- Factor the pure-star subinduction out of simultaneous certification,
so that a non-root star need not be shorter than the principal word. -/
theorem verify_both (a₀ : Archive b good lib t) (p : WRel J)
    (plain : ∀ d e, WordAt b d d e → Accepted J t d d e →
       ∀ y, lookup lib e y → J d (installed t (replyB d e y)))
    (step : ∀ d r e, WordAt b d r e → Accepted J t d r e →
      (∀ m, InPort m b → Accepted J t m m b) →
      ∀ out, Candidate b good lib r e out → J d (installed t out))
    (w : WordAt b d r e) : ∀ out, Candidate b good lib r e out → J d (installed t out) := by
  apply simultaneous s a₀ p _ w
  intro d r e h ih
  apply step _ _ _ h ih
  intro m u
  exact stars s a₀ p plain ⟨w.1,u.1,.inr rfl,u.2,.inr rfl⟩

#print axioms Facing.paid
#print axioms verify_both
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
