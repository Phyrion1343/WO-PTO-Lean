import OneYTruth.WeakTR.PortOrdinalSum

/-! Existence and endpoint properties of ordinal addition, using a collapse in the fixed model. -/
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

theorem sum_scale (o : IsOrd a) (u : IsOrd b) : ∃ g t, SumScale a b g t := by
  obtain ⟨d,h,r⟩ := sum_rows s o u
  obtain ⟨g,t,p⟩ := r.positions s
  have q (i) (v : mem i a) := p.at_point ((h _).mpr (.inl ⟨i,rfl,v⟩))
  have start : ∀ j, mem j a → lookup g (pair (zero A) j) j := by
    let P (j : Obj A) := mem j a → lookup g (pair (zero A) j) j
    have w : Wide P := fun j => Defined.arithmetic s
      ((j.mem (.const _ a)).imp ((Expr.const _ g).entry ((Expr.const _ (zero A)).pair j) j))
    refine Wide.induct s (P:=P) w ?_
    intro j ih m
    obtain ⟨v,k,_⟩ := q _ m
    suffices v = j by exact this ▸ k
    apply SetTree.ext
    intro y
    rw [p.predecessors _ _ k]
    constructor
    · rintro ⟨x,c,f,t⟩
      rcases (h _).mp c with ⟨i,rfl,w⟩|⟨i,rfl,w⟩
      · rcases pair_before.mp f with l|⟨_,l⟩
        · exact (SetTree.zero _ _ l).elim
        rwa [p.domain.single t (ih _ l w)]
      rcases pair_before.mp f with l|⟨l,_⟩
      · exact (SetTree.zero _ _ l).elim
      exact (tag₀₁ A l.symm).elim
    intro y₀
    have v₀ := o.1 _ m _ y₀
    exact ⟨_,(h _).mpr (.inl ⟨_,rfl,v₀⟩),pair_before.mpr (.inr ⟨rfl,y₀⟩),ih y y₀ v₀⟩
  have first (i) (l : mem i a) : mem i t := (p.onto _).mpr ⟨_,start _ l⟩
  have t₀ := p.ordinal r
  refine ⟨g,t,t₀,?_,?_,?_,fun _ _ _ v w => p.domain.single v w,?_,?_⟩
  · rcases SetTree.Build.compare _ _ o t₀ with l|l|l
    · exact .inl l
    · exact .inr l
    exact (SetTree.irrefl _ (first _ l)).elim
  · exact fun i l => (p.at_point ((h _).mpr (.inr ⟨i,rfl,l⟩))).imp (fun _ z => z.1)
  · intro i x k
    have m := (p.onto _).mpr ⟨_,k⟩
    refine ⟨?_,?_,m⟩
    · rcases (h _).mp (p.domain.domain k) with ⟨_,l,_⟩|⟨_,l,w⟩
      · exact (tag₀₁ A (pair_split l).1.symm).elim
      exact (pair_split l).2.symm ▸ w
    rcases SetTree.Build.compare _ _ o (member_ord t₀ m) with l|l|l
    · exact .inl l
    · exact .inr l
    exact (tag₀₁ A (pair_split (p.injective r (start _ l) k)).1).elim
  · intro i j x y a₀ b₀
    rw [p.lt r a₀ b₀,pair_before]
    exact ⟨fun z => (z.resolve_left (SetTree.irrefl _)).2,fun l => .inr ⟨rfl,l⟩⟩
  intro x n m
  obtain ⟨y,k⟩ := (p.onto _).mp m
  rcases (h _).mp (p.domain.domain k) with ⟨i,rfl,l⟩|⟨i,rfl,_⟩
  · obtain rfl := p.domain.single k (start _ l)
    exact (opposite (member_ord t₀ m) n l).elim
  exact ⟨_,k⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SumScale.first (p : SumScale a b g t) (l : mem (zero A) b) :
    lookup g (pair (tag₁ A) (zero A)) a := by
  obtain ⟨x,q⟩ := p.total _ l
  obtain ⟨_,u,v⟩ := p.bound q
  rcases u with z|rfl
  · obtain ⟨_,k⟩ := p.onto a (.inr rfl) (p.ord.1 _ v _ z)
    exact (SetTree.zero _ _ ((p.less k q).mp z)).elim
  exact q

#print axioms sum_scale
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
