import TBMS.PTO.FormulaTower
import OneYTruth.ACA.Join
import OneYTruth.ACA.Models

/-! A finite chain of witnesses can be read in a single principal
parameter extension. Induction over a restricted domain is inherited
from the original model. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
  {D : (N → Prop) → Prop} {P A Q : N → Prop}

theorem substitute (d : Definable W P Q) (h : Definable W Q A) : Definable W P A := by
  have lift (f : Fml) : Template W P (fun σ => f.Real W Q σ) := by
    induction f with
    | eq i j => exact DefFn.id W P i j
    | rel r i j => exact Definable₂.rel W P r i j
    | pred i => exact d.use i
    | neg f ih => exact ih.neg
    | and f g ih jh => exact ih.and jh
    | ex i f ih => exact ih.ex i
  obtain ⟨f,σ,i,e⟩ := h
  rw [show A = _ from funext fun x => propext (e x)]
  exact template_slice (lift f) σ i

theorem pack (m : ModelOf numberTruth W D) {ρ : Nat → N} {d : Nat} {Q A : N → Prop}
    (q : D Q) (a : D A) (h : Chain W D ρ d Q) :
    ∃ P, D P ∧ Definable W P A ∧ Definable W P Q ∧
      Chain W (fun x => D x ∧ Definable W P x) ρ d Q := by
  induction d generalizing Q A with
  | zero =>
    obtain ⟨P,p,b,c,_⟩ := Second.join (m.transfer (fun _ => False)) m.base a q q
    exact ⟨P,p,b,c,True.intro⟩
  | succ d ih =>
    obtain ⟨L,l,E,e,b,t,g⟩ := h
    obtain ⟨U,u,ua,uq,ue⟩ := Second.join (m.transfer (fun _ => False)) m.base a q e
    obtain ⟨P,p,pu,pl,r⟩ := ih l u g
    exact ⟨P,p,substitute pu ua,substitute pu uq,L,⟨l,pl⟩,E,⟨e,substitute pu ue⟩,
      b,fun _ z => t _ z.1,r⟩

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.pack
