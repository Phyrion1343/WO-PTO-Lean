import OneYTruth.WeakTR.Catalogue

/-! Finite families of Skolem requests can be imposed together, with all responses in HC. -/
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

def Supported (J : Obj A → Obj A → Prop) :=
  WRel J ∧ ∀ u v, L v → J u v → HC v

def Often (P : (Obj A → Prop) → Prop) :=
  ∃ J, Supported J ∧ ∀ M, Skolem.Seed M → (∀ x, M x → HC x) → Replies M J → P M

variable {U T : (Obj A → Prop) → Prop}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Often.imp (p : Often U)
    (k : ∀ M, Skolem.Seed M → (∀ x, M x → HC x) → U M → T M) : Often T := by
  obtain ⟨J,d,h⟩ := p
  exact ⟨J,d,fun M l u g => k M l u (h M l u g)⟩

omit [Nonempty N] [Nonempty R] in
theorem Often.base (h : ∀ M, Skolem.Seed M → (∀ x, M x → HC x) → U M) : Often U := by
  refine ⟨fun _ _ => False,⟨?_,fun _ _ _ t => t.elim⟩,fun _ a b _ => h _ a b⟩
  exact fun _ _ => Defined.arithmetic s (SetTree.Def.falsehood A _)

theorem Supported.either (p : Supported J) (q : Supported K) :
    Supported (Skolem.Either J K) := by
  constructor
  · intro X Γ i y h k
    refine Defined.or (exObj s ?_) (exObj s ?_)
    · intro Y Δ π m x u
      exact (Defined.arithmetic s ((h.comp (m.ground B)).eq ((Expr.const _ _).pair u))).and
        (p.1 u (k.comp (m.ground B)))
    intro Y Δ π m x u
    exact (Defined.arithmetic s ((h.comp (m.ground B)).eq ((Expr.const _ _).pair u))).and
      (q.1 u (k.comp (m.ground B)))
  rintro u v a (⟨x,_,b⟩|⟨x,_,b⟩)
  · exact p.2 _ _ a b
  exact q.2 _ _ a b

theorem Often.and (p : Often U) (q : Often T) : Often (fun M => U M ∧ T M) := by
  obtain ⟨J,h,a⟩ := p
  obtain ⟨K,l,b⟩ := q
  exact ⟨_,h.either s l,fun _ u v w =>
    ⟨a _ u v (Skolem.first u w),b _ u v (Skolem.second u w)⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Often.request (p : Supported J) : Often (fun M => Replies M J) :=
  ⟨J,p,fun _ _ _ h => h⟩

omit [Nonempty N] [Nonempty R] in
theorem Often.param (p : HC x) : Often (fun M => M x) := by
  have u : Supported (fun _ z => z = x) := by
    exact ⟨fun _ k => Defined.arithmetic s (k.eq (.const _ x)),fun _ _ _ e => e.symm ▸ p⟩
  apply (Often.request u).imp
  intro M a _ h
  obtain ⟨_,k,rfl⟩ := h _ (a.numbers A.raw.zero) ⟨x,p.inside,rfl⟩
  exact k

omit [Nonempty N] [Nonempty R] in
theorem transitive (A : Numbers B) :
    Often (fun M : Obj A → Prop => ∀ x, M x → ∀ y, mem y x → M y) := by
  let J (u v : Obj A) := L u ∧ L v ∧ Relative.Lookup u v ∧ HC v
  have l : Supported J := by
    refine ⟨?_,fun _ _ _ t => t.2.2.2⟩
    intro X Γ i j a b
    exact (Defined.arithmetic s (((Relative.Binary.pull (R:=Relative.Lookup)
      Relative.lookup_def a b)).and (Relative.hc_property b))).congr fun _ => by tauto
  refine (Often.request l).imp ?_
  intro M m k h x u y v
  obtain ⟨f,a⟩ := Relative.selected (k x u)
  obtain ⟨t,_,n,b,c⟩ := a.2.1
  obtain ⟨i,w⟩ := (c.2 _).mp (b _ n _ v)
  obtain ⟨j,rfl⟩ := (numbers A _).mp (c.1.domain w)
  have e : Relative.Lookup (pair x (num A j)) y := ⟨_,_,rfl,f,a.1,a,w⟩
  have y₀ := (k x u).down v
  obtain ⟨z,d,_,_,e',_⟩ := h _ (m.pair u (m.numbers j))
    ⟨y,y₀.inside,(m.sub u).pair (num_L _ _),y₀.inside,e,y₀⟩
  exact Relative.Lookup.single e' e ▸ d

#print axioms transitive
end Inner

end OneY.WeakTR.Source
