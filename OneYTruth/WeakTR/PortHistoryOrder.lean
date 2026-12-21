import OneYTruth.WeakTR.PortHistoryDef

/-! Kleene–Brouwer comparison of real-coded lists. A proper extension goes before the old history. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

def Ahead (K : Class₂ A) (f g : Obj A) :=
  ∃ i x, EqualBelow f g i ∧ lookup f i x ∧ ∀ y, lookup g i y → K x y

theorem ahead_low (k : WRel K) : WRel (Ahead K) := by
  intro X Γ f g a b
  refine exObj s ?_
  intro Y Δ π m i h
  refine exObj s ?_
  intro Z Θ ρ n x l
  let q := (m.trans n).ground B
  let w := h.comp (n.ground B)
  refine (equal_def s (a.comp q) (b.comp q) w).and
    ((Defined.arithmetic s ((a.comp q).entry w l)).and (allObj s ?_))
  intro T Ξ σ t y u
  let v := t.ground B
  exact (Defined.arithmetic s (((b.comp q).comp v).entry (w.comp v) u)).imp (k (l.comp v) u)

variable (o : Ordered d K)
include o

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Ahead.irr (p : Word d f) : ¬Ahead K f f := by
  rintro ⟨_,_,_,b,l⟩
  exact o.irr _ (p.in_set b) (l _ b)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Ahead.trans (p : Word d f) (q : Word d g) (r : Word d h)
    (a : Ahead K f g) (b : Ahead K g h) : Ahead K f h := by
  obtain ⟨i,x,e,u,t⟩ := a
  obtain ⟨j,y,l,v,w⟩ := b
  rcases SetTree.Build.compare _ _ (p.ord u) (q.ord v) with k|rfl|k
  · refine ⟨i,x,fun z a b c => l z ((q.ord v).1 _ k _ a) b (e z a b c),u,?_⟩
    intro z a
    exact t _ (l.symm q r v _ k _ a)
  · exact ⟨_,_,fun z a b c => l z a b (e z a b c),u,fun z a =>
      o.trans _ _ _ (p.in_set u) (q.in_set v) (r.in_set a) (t _ v) (w _ a)⟩
  exact ⟨j,y,fun z a b c => l z a b (e z ((p.ord u).1 _ k _ a) b c),e.symm p q u j k _ v,w⟩

theorem Ahead.cmp (p : Word d f) (q : Word d g) : Ahead K f g ∨ f = g ∨ Ahead K g f := by
  let Diff (i : Obj A) := ∃ x, (lookup f i x ∧ ¬lookup g i x) ∨ (lookup g i x ∧ ¬lookup f i x)
  by_cases a : ∃ i, IsOrd i ∧ Diff i
  · have d₀ : Wide Diff := by
      intro X Γ i v
      refine exObj s ?_
      intro Y Δ π m x h
      let y := v.comp (m.ground B)
      let b := Defined.arithmetic s ((Expr.const _ f).entry y h)
      let c := Defined.arithmetic s ((Expr.const _ g).entry y h)
      exact (b.and c.neg).or (c.and b.neg)
    obtain ⟨i,_,⟨x,b⟩,l⟩ := Wide.minimal s (P:=Diff) d₀ a
    have u : EqualBelow f g i := by
      intro j m y t
      exact Classical.byContradiction (fun n => l _ m ⟨_,.inl ⟨t,n⟩⟩)
    have v : EqualBelow g f i := by
      intro j m y t
      exact Classical.byContradiction (fun n => l _ m ⟨_,.inr ⟨t,n⟩⟩)
    rcases b with ⟨b,c⟩|⟨b,c⟩
    · by_cases w : Present g i
      · obtain ⟨y,z⟩ := w
        rcases o.cmp _ _ (p.in_set b) (q.in_set z) with h|rfl|h
        · exact .inl ⟨_,_,u,b,fun _ w => q.unique z w ▸ h⟩
        · exact (c z).elim
        exact .inr (.inr ⟨_,_,v,z,fun _ w => p.unique b w ▸ h⟩)
      exact .inl ⟨_,_,u,b,fun _ t => (w ⟨_,t⟩).elim⟩
    by_cases w : Present f i
    · obtain ⟨y,z⟩ := w
      rcases o.cmp _ _ (p.in_set z) (q.in_set b) with h|rfl|h
      · exact .inl ⟨_,_,u,z,fun _ w => q.unique b w ▸ h⟩
      · exact (c z).elim
      exact .inr (.inr ⟨_,_,v,b,fun _ w => p.unique z w ▸ h⟩)
    exact .inr (.inr ⟨_,_,v,b,fun _ t => (w ⟨_,t⟩).elim⟩)
  have u : Prefix f g := fun i x l => Classical.byContradiction fun b =>
    a ⟨_,p.ord l,x,.inl ⟨l,b⟩⟩
  have v : Prefix g f := fun i x l => Classical.byContradiction fun b =>
    a ⟨_,q.ord l,x,.inr ⟨l,b⟩⟩
  exact .inr (.inl (SetTree.ext fun z => ⟨p.sub u z,q.sub v z⟩))

#print axioms Ahead.cmp
#print axioms Ahead.trans
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
