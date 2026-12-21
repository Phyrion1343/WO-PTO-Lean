import OneYTruth.WeakTR.WideTerm

/-! Single-valued evaluation and a set of term codes, including for nonstandard terms. The outputs stay hereditarily countable. -/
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

theorem unique_value (b : Obj A) (d : WRel J) :
    ∀ i x y, Value b J i x → Value b J i y → x = y := by
  let P (i : Obj A) := ∀ x y, Value b J i x → Value b J i y → x = y
  have p : Wide P := by
    intro X Γ i k
    refine allObj s ?_
    intro Y Δ π m x l
    refine allObj s ?_
    intro Z Θ ρ n y h
    let α := k.comp ((m.trans n).ground B)
    exact (eval_def s b d α (l.comp (n.ground B))).imp
      ((eval_def s b d α h).imp (Defined.arithmetic s ((l.comp (n.ground B)).eq h)))
  refine Wide.strong s (P := P) p ?_
  rintro r h x y ⟨g,l,a⟩ ⟨k,m,s⟩
  have eq {i z w} (u : Below i r) (v : Graph.Entry (V A) g i z)
      (t : Graph.Entry (V A) k i w) : z = w :=
    h i u _ _ ⟨g,l,v⟩ ⟨k,m,t⟩
  have p := l _ _ a
  have q := m _ _ s
  rcases p with ⟨_,rfl⟩|⟨i,j,u,v,rfl,w,t,e⟩|⟨i,u,rfl,w,e⟩
  · rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨_,_,a,_⟩
    · exact (pair_split a).2
    · exact (tag₀₁ _ (pair_split a).1).elim
    exact (tag₀₂ _ (pair_split a).1).elim
  · rcases q with ⟨_,a⟩|⟨i',j',u',v',a,w',t',e'⟩|⟨_,_,a,_⟩
    · exact (tag₀₁ _ (pair_split a).1.symm).elim
    · obtain ⟨rfl,rfl⟩ := pair_split (pair_split a).2
      have r := (down_pair (tag₁ A) (pair i j)).2
      obtain rfl := eq ((down_pair i j).1.trans r) w w'
      obtain rfl := eq ((down_pair i j).2.trans r) t t'
      exact e.trans e'.symm
    exact (tag₁₂ _ (pair_split a).1).elim
  rcases q with ⟨_,a⟩|⟨_,_,_,_,a,_⟩|⟨i',u',a,w',e'⟩
  · exact (tag₀₂ _ (pair_split a).1.symm).elim
  · exact (tag₁₂ _ (pair_split a).1.symm).elim
  obtain rfl := (pair_split a).2
  obtain rfl := eq (down_pair (tag₂ A) i).2 w w'
  exact e.single e'

theorem bound_value (d : WRel J) (keep : ∀ u v, L v → J u v → HC v)
    (c : Obj A) (c₀ : SetTree.Closed c)
    (t : mem b c) (m : mem (omega A) c) (u : ∀ x, mem x b → HC x) :
    ∀ i x, Value b J i x → mem i c ∧ HC x := by
  let P (i : Obj A) := ∀ x, Value b J i x → mem i c ∧ HC x
  have e : Wide P := by
    intro X Γ i k
    refine allObj s ?_
    intro Y Δ π m x l
    exact (eval_def s b d (k.comp (m.ground B)) l).imp
      (Defined.arithmetic s (((k.comp (m.ground B)).mem (Expr.const _ c)).and (Relative.hc_property l)))
  have n (i : N) := c₀.trans _ m _ ((numbers _ _).mpr ⟨i,rfl⟩)
  refine Wide.strong s (P := P) e ?_
  rintro r h x ⟨g,l,a⟩
  rcases l _ _ a with ⟨k,rfl⟩|⟨i,j,u,v,rfl,w,t,e⟩|⟨i,u,rfl,w,e⟩
  · exact ⟨c₀.pair (n _) (c₀.trans _ t _ k),u _ k⟩
  · have a := (down_pair (tag₁ A) (pair i j)).2
    obtain ⟨l₁,u₁⟩ := h _ ((down_pair i j).1.trans a) _ ⟨g,l,w⟩
    obtain ⟨l₂,u₂⟩ := h _ ((down_pair i j).2.trans a) _ ⟨g,l,t⟩
    exact ⟨c₀.pair (n _) (c₀.pair l₁ l₂),e.symm ▸ u₁.pair u₂⟩
  exact ⟨c₀.pair (n _) (h _ (down_pair (tag₂ A) i).2 _ ⟨g,l,w⟩).1,keep _ _ e.1 e.2.1⟩

#print axioms unique_value
#print axioms bound_value
end Inner

end OneY.WeakTR.Source
