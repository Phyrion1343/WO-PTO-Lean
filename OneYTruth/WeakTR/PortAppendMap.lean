import OneYTruth.WeakTR.PortBoundWords

/-! Extending a column map by the newly installed template, including the empty-template case. -/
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


def AppendMap (D : Class₂ A) (u g g' i v : Obj A) :=
  (mem i u ∧ D i v) ∨ ∃ j, Offset g j i ∧ Offset g' j v

theorem appendMap_low (k : WRel D) (u g g' : Obj A) : WRel (AppendMap D u g g') := by
  intro X Γ i v a b
  refine (short_low s k u a b).or (exObj s ?_)
  intro Y Δ π m j q
  exact (offset_low s g q (a.comp (m.ground B))).and
    (offset_low s g' q (b.comp (m.ground B)))

variable (sm : SumScale u r g e) (lg : SumScale u' r g' e') (ord : IsOrd r)
    (src : Frame d p₀ f l₀) (col : Columns D d f l₀ d' f' l₁)
    (end₀ : D u u') (lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w))
include sm lg ord src col end₀ lt

omit src end₀ lt [Nonempty N] [Nonempty R] in
theorem AppendMap.single : Single (AppendMap D u g g') := by
  have h := offset_suffix s sm
  rintro _ _ _ (⟨m,p⟩|⟨_,p,q⟩) (⟨n,r⟩|⟨_,r,t⟩)
  · exact col.single p r
  · exact (h.lower r m).elim
  · exact (h.lower p n).elim
  obtain rfl := h.injective ord p r
  exact lg.single q t

omit ord src col in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AppendMap.ends (p : AppendMap D u g g' i v) : mem i e ∧ mem v e' := by
  rcases p with ⟨m,p⟩|⟨_,p,q⟩
  · exact ⟨sm.start.down sm.ord m,lg.start.down lg.ord ((lt _ _ _ _ p end₀).mp m)⟩
  exact ⟨(sm.bound p).2.2,(lg.bound q).2.2⟩

omit ord lt [Nonempty N] [Nonempty R] in
theorem AppendMap.all (i : Obj A) (m : mem i e) : ∃ v, AppendMap D u g g' i v := by
  rcases (offset_suffix s sm).cover i m with h|⟨_,p⟩
  · obtain ⟨_,q⟩ := col.all _ (src.tree.ord.1 _ (col.ends end₀).1 _ h)
    exact ⟨_,.inl ⟨h,q⟩⟩
  obtain ⟨_,q⟩ := lg.total _ (sm.bound p).1
  exact ⟨_,.inr ⟨_,p,q⟩⟩

omit ord src col in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AppendMap.less (p : AppendMap D u g g' i v) (q : AppendMap D u g g' j w) :
    mem i j ↔ mem v w := by
  have old {j w y} (a : D i v) (m : mem i u) (b : Offset g y j) (c : Offset g' y w) :
      mem i j ∧ mem v w :=
    ⟨(sm.bound b).2.1.down (member_ord sm.ord (sm.bound b).2.2) m,
     (lg.bound c).2.1.down (member_ord lg.ord (lg.bound c).2.2) ((lt _ _ _ _ a end₀).mp m)⟩
  rcases p with ⟨m,p⟩|⟨_,p,r⟩ <;> rcases q with ⟨n,q⟩|⟨_,q,t⟩
  · exact lt _ _ _ _ p q
  · exact ⟨fun _ => (old p m q t).2,fun _ => (old p m q t).1⟩
  · exact iff_of_false
      (fun h => opposite (member_ord sm.ord (sm.bound p).2.2) (sm.bound p).2.1
        ((sm.start.ord sm.ord).1 _ n _ h))
      (fun h => opposite (member_ord lg.ord (lg.bound r).2.2) (lg.bound r).2.1
        ((lg.start.ord lg.ord).1 _ ((lt _ _ _ _ q end₀).mp n) _ h))
  exact (sm.less p q).trans (lg.less r t).symm

#print axioms AppendMap.less

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
