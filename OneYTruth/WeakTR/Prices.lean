import OneYTruth.WeakTR.Simulates

/-! Strict descent with internally definable witnesses. When a history is extended the secondary mark may be reset. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

theorem no_bad (p : WRel J) (k : Wide S) (d : WRel D)
    (first : S x) (cost : ∀ x, S x → Bad J x → ∃ i, D x i ∧ IsOrd i)
    (next : ∀ x i, S x → Bad J x → D x i → ∃ y j, S y ∧ Bad J y ∧ D y j ∧ mem j i) :
    ¬Bad J x := by
  intro h
  let P x := S x ∧ Bad J x
  have r : Wide P := fun z => (k z).and (Bad.wide s (J:=J) p z)
  obtain ⟨i,a,b⟩ := cost _ first h
  obtain ⟨y,j,⟨u,v⟩,w,_,l⟩ := least_cost s (S:=P) (D:=D) r d ⟨x,i,⟨first,h⟩,a,b⟩
  obtain ⟨z,t,f,g,a,b⟩ := next _ _ u v w
  exact l _ _ ⟨f,g⟩ a b

/-- A pair in lexicographic order, with both components internal ordinals. -/
def lowers (a b i j : Obj A) := mem i a ∨ i = a ∧ mem j b

def Attached (S : Obj A → Prop) (D : Class₂ A) (i : Obj A) :=
  ∃ x j, S x ∧ D x (pair i j) ∧ IsOrd j

theorem lex_min (k : Wide S) (d : WRel D)
    (v : ∃ x a b, S x ∧ D x (pair a b) ∧ IsOrd a ∧ IsOrd b) :
    ∃ x a b, S x ∧ D x (pair a b) ∧ IsOrd a ∧ IsOrd b ∧
      ∀ y i j, S y → D y (pair i j) → IsOrd j → ¬lowers a b i j := by
  have t : Wide (Attached S D) := by
    intro X Γ i h
    refine exObj s ?_
    intro Y Δ π m x e
    refine exObj s ?_
    intro Z Θ ρ n j f
    let u := e.comp (n.ground B)
    exact (k u).and ((d u ((h.comp ((m.trans n).ground B)).pair f)).and
      (Defined.arithmetic s f.ordinal))
  obtain ⟨x,a,b,f,g,p,q⟩ := v
  obtain ⟨i,o,⟨u,w,h,l,r⟩,m⟩ :=
    Wide.minimal s (P:=Attached S D) t ⟨a,p,x,b,f,g,q⟩
  let E x j := D x (pair i j)
  have e : WRel E := fun x j => d x ((Expr.const _ i).pair j)
  obtain ⟨z,j,y,c,b,t⟩ := least_cost s (S:=S) (D:=E) k e ⟨u,w,h,l,r⟩
  refine ⟨z,i,j,y,c,o,b,?_⟩
  rintro v a b p q r (s | ⟨rfl,s⟩)
  · exact m _ s ⟨v,b,p,q,r⟩
  exact t _ _ p q s

theorem no_bad_lex (p : WRel J) (k : Wide S) (d : WRel D)
    (first : S x) (cost : ∀ x, S x → Bad J x → ∃ a b, D x (pair a b) ∧ IsOrd a ∧ IsOrd b)
    (next : ∀ x a b, S x → Bad J x → D x (pair a b) →
      ∃ y i j, S y ∧ Bad J y ∧ D y (pair i j) ∧ IsOrd j ∧ lowers a b i j) :
    ¬Bad J x := by
  intro h
  let P x := S x ∧ Bad J x
  have r : Wide P := fun z => (k z).and (Bad.wide s (J:=J) p z)
  obtain ⟨a,b,e⟩ := cost _ first h
  obtain ⟨y,i,j,⟨u,v⟩,w,_,_,l⟩ :=
    lex_min s (S:=P) (D:=D) r d ⟨x,a,b,⟨first,h⟩,e⟩
  obtain ⟨z,m,n,f,g,t,o,b⟩ := next _ _ _ u v w
  exact l _ _ _ ⟨f,g⟩ t o b

#print axioms no_bad_lex
end Play
end Countable
end Inner

end OneY.WeakTR.Source
