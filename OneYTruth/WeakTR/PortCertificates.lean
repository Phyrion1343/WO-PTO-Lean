import OneYTruth.WeakTR.PortReply

/-! Simultaneous sealing of A and B answers. A saved-root answer has a nonempty star tail. An old catalogue answer can have an empty tail. Arity is always part of the call. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

variable {lib good scene top key out u₀ v₀ : Obj A} {σ₀ σ₁ σ₂ σ₃ : X → Obj A}

/-- The code of an answer carries the fixed table, even when the template
contains another call to that same table. -/
noncomputable def installed (t out : Obj A) := pair t out

def Candidate (b good lib r e out : Obj A) :=
  (mem r b ∧ e = b ∧ ∃ y, mem y good ∧ out = replyA r y) ∨
    (∃ x, lookup lib e x ∧ out = replyB r e x)

def Certified (J : Class₂ A) (b good lib t z : Obj A) :=
  ∀ d r e, z = triple d r e → ∀ out,
    Candidate b good lib r e out → J d (installed t out)

def Accepted (J : Class₂ A) (t d r e : Obj A) :=
  ∀ m v j, Slice d r e m v j → ∀ out, lookup t (triple m v j) out → J m (installed t out)

theorem candidate_def (b good lib : Obj A)
    (a : Shown B Γ p) (u : Shown B Γ q) (v : Shown B Γ l) :
    Defined B Γ (fun x => Candidate b good lib (p x) (q x) (l x)) := by
  refine ((Defined.arithmetic s (a.mem (.const _ b))).and
    ((Defined.arithmetic s (u.eq (.const _ b))).and (exObj s ?_))).or (exObj s ?_)
  · intro Y Δ π m y h
    let g := m.ground B
    exact Defined.arithmetic s ((h.mem (.const _ good)).and ((v.comp g).eq
      ((Expr.const _ (tag₀ A)).pair ((a.comp g).pair h))))
  intro Y Δ π m x h
  let g := m.ground B
  exact Defined.arithmetic s (((Expr.const _ lib).entry (u.comp g) h).and ((v.comp g).eq
    ((Expr.const _ (tag₁ A)).pair ((a.comp g).pair ((u.comp g).pair h)))))

theorem certified_def (b good lib t : Obj A) (k : WRel J) :
    Wide (Certified J b good lib t) := by
  intro X Γ x u
  refine allObj s ?_
  intro Y Δ π m d y
  refine allObj s ?_
  intro Z Θ ρ n r h
  refine allObj s ?_
  intro T Ξ σ f e w
  let g := (m.trans (n.trans f)).ground B
  let l := h.comp (f.ground B)
  let a := y.comp ((n.trans f).ground B)
  refine (Defined.arithmetic s ((u.comp g).eq (a.pair (l.pair w)))).imp (allObj s ?_)
  intro W Λ τ o z q
  let b₀ := o.ground B
  exact (candidate_def s b good lib (l.comp b₀) (w.comp b₀) q).imp
    (k (a.comp b₀) ((Expr.const _ t).pair q))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem candidate_of_read
    (p : Returned b good lib r' e' out) (l : Archive b good lib t)
    (k : lookup t (triple m v j) out) : Candidate b good lib r' e' out := by
  rcases p with ⟨rfl,y,g,z⟩|p
  · obtain ⟨_,_,q⟩ := query_iff.mp ((l.exact _ _).mp k)
    rcases q with ⟨_,_,_,_,_,_,_,_,f⟩|⟨_,a,i,u,m₀,n,c,_,f⟩
    · exact (tag₀₁ A (pair_split (z.symm.trans f)).1).elim
    have u₀ := (pair_split (pair_split (z.symm.trans f)).2).1
    have t' := (query_iff.mp ((l.exact _ _).mp k)).1
    exact .inl ⟨u₀.symm ▸ t'.2.2.2.2.down t'.1 (c.down t'.right n.1),rfl,_,g,z⟩
  exact .inr p

theorem simultaneous (l : Archive b good lib t) (p : WRel J)
    (step : ∀ d r e, WordAt b d r e → Accepted J t d r e →
      ∀ out, Candidate b good lib r e out → J d (installed t out))
    (w : WordAt b d r e) : ∀ out, Candidate b good lib r e out → J d (installed t out) := by
  have u : Certified J b good lib t (triple d r e) := by
    refine induction s (S:=Certified J b good lib t) b (certified_def s b good lib t p) ?_ d r e w
    intro d r e h ih d' r' e' eq
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj eq
    apply step _ _ _ h
    intro m v j k out t₀
    obtain ⟨r₀,e₀,a₀,q⟩ := decode l h k t₀
    exact ih _ _ _ a₀ _ _ _ rfl out (candidate_of_read q l t₀)
  exact u d r e rfl

#print axioms simultaneous
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
