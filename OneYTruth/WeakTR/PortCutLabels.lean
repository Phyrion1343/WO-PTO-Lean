import OneYTruth.WeakTR.PortHiddenCut

/-! A reset or ordinary deletion changes no earlier hidden label. The actual parent, if present, is visible and free of old charges. -/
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


def TrimLabels (p l i m t : Obj A) :=
  (m = zero A ∧ Exact (lookup l) i t) ∨ DeltaLabels p l i m t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TrimLabels.keep (q : TrimLabels p₀ l₀ i m l₁)
    (src : Frame d p₀ f l₀) (n : mem j i) (h : ¬lookup p₀ i j) : lookup l₁ j x ↔ lookup l₀ j x := by
  rcases q with ⟨_,q⟩|q
  · exact (q.before _ _ n).symm
  constructor
  · intro p
    obtain ⟨_,_,v,⟨l,_⟩|⟨_,rfl⟩⟩ := ((Exact.get q).mp p).2
    · exact (h l).elim
    exact v
  intro v
  obtain ⟨_,_,k⟩ := src.mark (src.data.domain v)
  obtain rfl := src.data.single v k
  exact (Exact.get q).mpr ⟨n,_,_,k,.inr ⟨h,rfl⟩⟩


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TrimLabels.kind (q : TrimLabels p₀ l₀ i m l₁) (n : mem j i) :
    Kind l₀ j x ↔ Kind l₁ j x := by
  rcases q with ⟨_,q⟩|q
  · simp only [Kind,← q.before j _ n]
  refine ⟨DeltaLabels.kind q n,?_⟩
  rintro ⟨_,p⟩
  obtain ⟨_,_,k,⟨_,t⟩|⟨_,t⟩⟩ := ((Exact.get q).mp p).2
  · exact (pair_split t).1.symm ▸ (show Kind l₀ j _ from ⟨_,k⟩)
  exact (pair_split t).1.symm ▸ (show Kind l₀ j _ from ⟨_,k⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TrimLabels.reset (q : TrimLabels p₀ l₀ i m l₁)
    (src : Frame d p₀ f l₀) (l : Bare d p₀ l₀ i) (r : lookup p₀ i j) :
    MarkAt l₁ j m := by
  rcases q with ⟨rfl,q⟩|q
  · obtain ⟨_,k⟩ := l.parent r
    exact ⟨_,q.get.mpr ⟨src.tree.back l.1.1 r,k⟩⟩
  exact DeltaLabels.written src l.1.1 q r

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

variable (rw₀ : Exact (lookup f') v W₁) (rl₀ : TrimLabels p₁ l₁ v m l₃)
include rw₀ rl₀

theorem Projection.retain_receipt (q : Receipt J D scene g h a p₀ j w e p₁ f' l₁ x y) :
    Receipt J (Short D i) scene g h a p₂ j w v p₃ W₁ l₃ x y := by
  have range := pr.retain_all s (j:=j) last₀ end₀ pv pw vis raw
  rcases q with ⟨rfl,k⟩|⟨b,⟨_,_,_,_,_,rfl,t,n,l,eq⟩,c⟩
  · exact .inl ⟨rfl,fun z m q => by
      obtain ⟨h,r⟩ := (range z).mp ⟨m,q⟩
      exact k z h r⟩
  refine .inr ⟨_,⟨_,_,_,_,_,rfl,t,n,⟨l.low,l.single,?_,l.all,fun a b => l.lt a b,?_,?_,?_⟩,
    fun z => (eq z).trans (range z).symm⟩,c⟩
  · intro i z r
    exact ⟨(l.ends r).1,((range z).mpr ((eq z).mp ⟨_,r⟩)).1⟩
  · intro i z w r
    have z₀ := ((range z).mpr ((eq z).mp ⟨_,r⟩)).1
    exact (pw.before _ _ z₀).symm.trans (l.parent r)
  · intro i z w r h
    have z₀ := (eq z).mp ⟨_,r⟩
    have ne : ¬lookup p₁ v z := by
      intro p
      obtain ⟨_,_,b⟩ := (pr.spine.parent last₀).mp p
      exact z₀.2.not_visible s pr.spine pr.vis.tree pr.raw.tree b
    exact (rl₀.keep pr.raw ((range z).mpr z₀).1 ne).mpr (l.label r h)
  intro i z w y r h k
  exact l.word r h (rw₀.get.mp k).2

#print axioms Projection.retain_receipt

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
