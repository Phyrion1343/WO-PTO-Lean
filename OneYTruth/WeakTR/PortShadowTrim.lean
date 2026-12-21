import OneYTruth.WeakTR.PortShadowKeep

/-! Deletion and delta at a visible last column. -/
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

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

variable {arity : Obj A}

section
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

variable (last₀ : D i v) (tip₀ : Bare e p₁ l₁ v)
include last₀ tip₀

theorem Shadow.trim
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
    (vw₀ : Exact (lookup f) i W₀) (rw₀ : Exact (lookup f') v W₁)
    (vl₀ : TrimLabels p₀ l₀ i m l₂) (rl₀ : TrimLabels p₁ l₁ v m l₃) :
    Shadow lib arity J (Short D i) scene g h a i p₂ W₀ l₂ v p₃ W₁ l₃ := by
  have sp := pr.spine.shorter s last₀ pr.vis.tree pv pw
  refine ⟨vis,raw,sp,fun _ => pr.cut_cover s last₀ pv pw,?_,?_,?_⟩
  · rintro j w x y ⟨b,t⟩ u v
    have a := (vw₀.get.mp u).2
    exact pr.vis.shrink (pr.spine.ends last₀).1 b a (pr.word t a (rw₀.get.mp v).2)
  · intro j w x p h
    exact (vl₀.kind (sp.ends p).1).mp (pr.kind p.2 ((rl₀.kind (sp.ends p).2).mpr h))
  intro j w x y r t b
  have q := (sp.ends r).2
  by_cases e : lookup p₁ v w
  · obtain ⟨k,p,c⟩ := (pr.spine.parent last₀).mp e
    obtain rfl := pr.spine.inj pr.vis.tree.ord c r.2
    obtain rfl := t.unique raw.data.single (rl₀.reset pr.raw tip₀ e)
    obtain rfl := b.unique vis.data.single (vl₀.reset pr.vis (pr.bare s last₀ tip₀) p)
    refine .inl ⟨rfl,?_⟩
    intro z n h
    obtain ⟨l,u⟩ := (pr.retain_all s last₀ tip₀.1 pv pw vis raw z).mp ⟨n,h⟩
    exact Spine.clean pr.raw.tree last₀ tip₀.1 (.edge p) l u
  have e' : ¬ lookup p₀ i j := fun p => e ((pr.spine.parent last₀).mpr ⟨_,p,r.2⟩)
  obtain ⟨_,h⟩ := t
  obtain ⟨_,k⟩ := b
  exact pr.retain_receipt s last₀ tip₀.1 pv pw vis raw rw₀ rl₀
    (pr.charge r.2 ⟨_,(rl₀.keep pr.raw q e).mp h⟩
      ⟨_,(vl₀.keep pr.vis (sp.ends r).1 e').mp k⟩)

theorem Shadow.delete (r : Erase p₁ f' l₁ v z) :
    ∃ y, Erase p₀ f l₀ i y ∧ Framed y ∧ Shadowed lib arity J scene g h a z y := by
  have raw := r.frame s pr.raw tip₀.1.1
  obtain ⟨_,_,_,rfl,x,y,t⟩ := r
  obtain ⟨_,⟨_,_,_,rfl,p,b,c⟩,vis⟩ := pr.vis.erase s (pr.spine.ends last₀).1
  refine ⟨_,⟨_,_,_,rfl,p,b,c⟩,vis,?_⟩
  exact (pr.trim s last₀ tip₀ p x (Framed.unpack.mp vis) (Framed.unpack.mp raw)
    b y (.inl ⟨rfl,c⟩) (.inl ⟨rfl,t⟩)).code s

theorem Shadow.delta (r : Delta p₁ f' l₁ v m z) :
    ∃ y, Delta p₀ f l₀ i m y ∧ Framed y ∧ Shadowed lib arity J scene g h a z y := by
  have raw := r.frame s pr.raw tip₀.1.1
  obtain ⟨_,_,_,rfl,x,y,t⟩ := r
  obtain ⟨_,⟨_,_,_,rfl,p,b,c⟩,vis⟩ := pr.vis.delta s (pr.spine.ends last₀).1 m
  refine ⟨_,⟨_,_,_,rfl,p,b,c⟩,vis,?_⟩
  exact (pr.trim s last₀ tip₀ p x (Framed.unpack.mp vis) (Framed.unpack.mp raw)
    b y (.inr c) (.inr t)).code s

end

section
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

theorem Shadow.fresh (_b : Short D i j w) (q : lookup p₀ i j) :
    Tip (Short D i) p₂ v p₃ j v := by
  refine ⟨.inr rfl,fun _ _ a => (pr.spine.lt a.2 last₀).mp a.1,?_⟩
  intro z n
  refine iff_of_false ?_ (fun t => t n)
  intro h
  obtain ⟨m,r⟩ := (pr.retain_all s last₀ end₀ pv pw vis raw z).mp ⟨n,h⟩
  exact Spine.clean pr.raw.tree last₀ end₀ (.edge q) m r

end

section
variable (pr₀ : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr₀

theorem Shadow.descendant (k : Hidden D p₀ p₁ i z) (m : mem w e)
    (q : Trace (lookup p₁) w z) : Hidden D p₀ p₁ i w := by
  obtain ⟨v,p,h⟩ := k.1
  have tr := pr₀.raw.tree
  have vis := pr₀.vis.tree
  have sp := pr₀.spine
  have r := q.trans h
  have l := q.le s tr.inside m (member_ord tr.ord m) (fun _ _ a b => tr.back a b)
  refine ⟨⟨_,p,r⟩,?_,fun _ _ b t => l.down (member_ord tr.ord m) (k.2.2 _ _ b t)⟩
  intro j u a t
  rcases SetTree.Build.compare _ _ (member_ord tr.ord (sp.ends a).2)
    (member_ord tr.ord (q.inside m tr.inside)) with f|f|f
  · exact k.2.1 _ _ a (tr.trace_interval s m t l (.inl f))
  · subst u
    exact (k.not_visible s sp vis tr a).elim
  have y := tr.trace_interval s m r (t.le s tr.inside m
    (member_ord tr.ord m) (fun _ _ a b => tr.back a b))
    (.inl ((member_ord tr.ord (sp.ends a).2).1 _ f _ (k.after p)))
  exact (SetTree.irrefl _ ((member_ord tr.ord (sp.ends a).2).1 _ f _
    (k.2.2 _ _ a (sp.down s vis tr a p y)))).elim

end

#print axioms Shadow.delete

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
