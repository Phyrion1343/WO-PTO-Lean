import OneYTruth.WeakTR.PortEndDrop

/-! Restricting to corresponding open prefixes preserves the entire partition into visible columns and hidden tails. -/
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

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

omit end₀ vis raw in
theorem Projection.retain (m : mem z v) (q : Hidden D p₀ p₁ j z) :
    Hidden (Short D i) p₂ p₃ j z := by
  obtain ⟨y,b,t⟩ := q.1
  have m₀ := (pr.spine.ends last₀).2
  have n := (pr.spine.lt b last₀).mpr ((member_ord pr.raw.tree.ord m₀).1 _ m _ (q.after b))
  have up₀ (x w) (r : mem x i) (h : Trace (lookup p₀) x w) :
      Trace (lookup p₂) x w :=
    pv.before.trace s pr.vis.tree (.inl (pr.spine.ends last₀).1) r h
  refine ⟨⟨y,⟨n,b⟩,pw.before.trace s pr.raw.tree (.inl m₀) m t⟩,?_,?_⟩
  · rintro k w ⟨l,p⟩ h
    exact up₀ j k n (q.2.1 _ _ p (h.mono fun _ _ x => (pw.get.mp x).2))
  rintro k w ⟨l,p⟩ h
  exact q.2.2 _ _ p (h.mono fun _ _ x => (pv.get.mp x).2)

omit end₀ in
theorem Projection.partition (m : mem z v) :
    Hidden (Short D i) p₂ p₃ j z ↔ Hidden D p₀ p₁ j z := by
  refine ⟨?_,pr.retain s last₀ pv pw m⟩
  intro q
  have sp := pr.spine.shorter s last₀ pr.vis.tree pv pw
  rcases pr.cover _ (pr.raw.tree.ord.1 _ (pr.spine.ends last₀).2 _ m) with ⟨k,r⟩|⟨k,r⟩
  · exact (q.not_visible s sp vis.tree raw.tree ⟨(pr.spine.lt r last₀).mpr m,r⟩).elim
  have eq := q.unique s sp vis.tree raw.tree (pr.retain s last₀ pv pw m r)
  exact eq.symm ▸ r

theorem Projection.retain_all (z : Obj A) :
    (mem z v ∧ Hidden (Short D i) p₂ p₃ j z) ↔ mem z e ∧ Hidden D p₀ p₁ j z := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨pr.raw.tree.ord.1 _ end₀.1 _ l,(pr.partition s last₀ pv pw vis raw l).mp h⟩
  rintro ⟨l,h⟩
  have n := (end₀.2 _ l).resolve_right (fun t => h.not_visible s pr.spine pr.vis.tree
    pr.raw.tree (t.symm ▸ last₀))
  exact ⟨n,pr.retain s last₀ pv pw n h⟩

omit end₀ vis raw in
theorem Projection.cut_cover (m : mem z v) :
    (∃ j, Short D i j z) ∨ ∃ j, Hidden (Short D i) p₂ p₃ j z := by
  rcases pr.cover _ (pr.raw.tree.ord.1 _ (pr.spine.ends last₀).2 _ m) with ⟨k,r⟩|⟨k,r⟩
  · exact .inl ⟨_,(pr.spine.lt r last₀).mpr m,r⟩
  exact .inr ⟨k,pr.retain s last₀ pv pw m r⟩

#print axioms Projection.retain_all

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
