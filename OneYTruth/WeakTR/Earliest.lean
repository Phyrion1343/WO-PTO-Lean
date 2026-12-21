import OneYTruth.WeakTR.InnerRecursion

/-! The first code in the constructible enumeration orders constructible objects. Least members also exist for externally definable predicates. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Choice
open Letters


def Early (x y : Obj A) :=
  ∃ i, L i ∧ Read i x ∧ ∀ j, L j → Read j y → mem i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem early_def : Relative.Binary (@Early N R O B A) := by
  intro X Γ x y a b
  refine Relative.exL ?_
  intro Y Δ π m i h
  refine (Relative.read_def h (a.comp m)).and (Relative.allL ?_)
  intro Z Θ ρ n j k
  exact (Relative.read_def k (b.comp (m.trans n))).imp (Relative.Def.mem (h.comp n) k)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ir (x : Obj A) : ¬Early x x := by
  rintro ⟨i,d,h,k⟩
  exact SetTree.irrefl i (k i d h)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem trans (p : Early x y) (q : Early y z) : Early x z := by
  obtain ⟨i,l,h,u⟩ := p
  obtain ⟨j,m,g,v⟩ := q
  exact ⟨i,l,h,fun _ _ t => t.ord.1 _ (v _ (ord_L t.ord) t) _ (u j m g)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem total (a : L x) (b : L y) : x = y ∨ Early x y ∨ Early y x := by
  have d : SetTree.Property (fun z => z = x ∨ z = y) :=
    fun h => (h.eq (.const _ x)).or (h.eq (.const _ y))
  obtain ⟨z,_,u,i,r,v⟩ := Letters.select (P:=fun z => z = x ∨ z = y) d ⟨x,a,.inl rfl⟩
  by_cases e : x = y
  · exact .inl e
  rcases u with rfl|rfl
  · refine .inr (.inl ⟨i,ord_L r.ord,r,fun j _ h => ?_⟩)
    rcases SetTree.Build.compare _ _ r.ord h.ord with m|rfl|m
    · exact m
    · exact (e (r.single h)).elim
    exact (v _ m _ h b (.inr rfl)).elim
  refine .inr (.inr ⟨i,ord_L r.ord,r,fun j _ h => ?_⟩)
  rcases SetTree.Build.compare _ _ r.ord h.ord with m|rfl|m
  · exact m
  · exact (e (h.single r)).elim
  exact (v _ m _ h a (.inl rfl)).elim

theorem least (d : WRel J) (i : Obj A) (e : ∃ x, L x ∧ IsReal x ∧ J i x) :
    ∃ x, L x ∧ IsReal x ∧ J i x ∧ ∀ y, L y → IsReal y → J i y → ¬Early y x := by
  have p : Wide (fun x => IsReal x ∧ J i x) := by
    intro X Γ x a
    exact (Defined.arithmetic s (a.subset (.const _ (omega A)))).and (d (.const _ i) a)
  obtain ⟨x,l,⟨u,v⟩,k,r,h⟩ := Wide.select s (P:=fun x => IsReal x ∧ J i x) p e
  refine ⟨x,l,u,v,?_⟩
  rintro y m a b ⟨j,_,q,t⟩
  exact h _ (t k (ord_L r.ord) r) _ q m ⟨a,b⟩

#print axioms least
end Choice

end Inner

end OneY.WeakTR.Source
