import OneYTruth.WeakTR.PortTail

/-! §3.2, (7). A shortest list leading to a bad locked state has a good tail, with the same endpoint J and the actual original locked state held fixed. -/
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

theorem single_low (h₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Single (lookup (p τ))) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s ((h₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
      (Defined.imp (Defined.arithmetic s ((h₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
      (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))

theorem listAt_low (f₀ : Shown B Γ p) (u₀ : Shown B Γ q) (x₀ : Shown B Γ l) (j₀ : Shown B Γ α) (a₀ : Shown B Γ β) (h₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => ListAt (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (Defined.arithmetic s (a₀.mem (Expr.const _ (omega A))))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (h₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
            (Defined.and (span_def s (Expr.const _ (zero A)) (a₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
            (cutAt_low s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (j₀.comp ((m1.trans (m2.trans m3)).ground B)) h3))))))
    (Defined.and (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (span_def s (Expr.const _ (zero A)) (a₀.comp (m4.ground B)) h4)
        (by
          refine exObj s ?_
          intro X5 C5 π5 m5 v5 h5
          exact (Defined.arithmetic s ((h₀.comp ((m4.trans m5).ground B)).entry (h4.comp (m5.ground B)) h5)))))
    (single_low s h₀))))


def Leads (K D : Class₂ A) (f u x j a : Obj A) :=
  ∃ h y, ListAt f u x j a h ∧ D h y ∧ Bad K y

theorem leads_low (k : WRel K) (r : WRel D) (f u x j : Obj A) : Wide (Leads K D f u x j) := by
  intro X Γ a v
  refine exObj s ?_
  intro Y Δ π m h l
  refine exObj s ?_
  intro Z Θ ρ n y t
  let z := l.comp (n.ground B)
  exact (listAt_low s (.const _ _) (.const _ _) (.const _ _) (.const _ _)
    (v.comp ((m.trans n).ground B)) z).and ((r z t).and (Bad.wide s k t))

theorem shortest (k : WRel K) (r : WRel D) (l : Leads K D f u x j a)
    (del : ¬ Leads K D f u x j (zero A)) :
    ∃ n h y m n' h', ListAt f u x j n h ∧ D h y ∧ Bad K y ∧
      lookup h (tag₁ A) m ∧ CutAt f u x j m ∧ Register.Later n' n ∧
      Tail h h' ∧ ListAt f u x j n' h' ∧ ∀ z, D h' z → ¬Bad K z := by
  have o : IsOrd a := by obtain ⟨_,_,q,_⟩ := l; exact q.ord
  obtain ⟨n,b,p,e⟩ := Wide.minimal s (P:=Leads K D f u x j)
    (leads_low s k r f u x j) ⟨_,o,l⟩
  have pos : mem (zero A) n := (at_zero b).resolve_left (fun h => del (h.symm ▸ p))
  obtain ⟨h,y,v,w,t⟩ := p
  obtain ⟨m,q,i⟩ := v.head pos
  obtain ⟨n',j'⟩ := precedes v.1 pos
  obtain ⟨h',z,u'⟩ := tail s v j'
  exact ⟨_,_,_,_,_,_,v,w,t,q,i,j',z,u',fun _ h g => e _ j'.1 ⟨_,_,u',h,g⟩⟩

#print axioms shortest
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
