import OneYTruth.WeakTR.PortExposedLow

/-! A copy preserving bottom edges, lengths, types and all internal addresses. -/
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

structure Replica (D : Class₂ A) (d p f l e p' f' l' : Obj A) : Prop where
  low : WRel D
  single : Single D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  back : ∀ {i v j}, D i v → mem j i → ∃ w, D j w ∧ mem w v
  parent : ∀ {i v j}, D i v → lookup p i j → ∃ w, D j w ∧ lookup p' v w
  kind : ∀ {i v k}, D i v → Kind l i k → Kind l' v k
  size : ∀ {i v c}, D i v → SizeAt f i c → SizeAt f' v c
  mirror : ∀ {i v j w}, D i v → (Link f' j v w ↔ ∃ y, Link f j i y ∧ D y w)

structure Tables (d p f l : Obj A) : Prop where
  size : mem d (omega A)
  edges : Entries p d
  tree : Preorder (lookup p) d
  full : Total f d
  data : Total l d
  words : HasWords f d

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.tables (p : Frame d p₀ f l₀) : Tables d p₀ f l₀ :=
  ⟨p.size,p.edges,p.tree,p.full,p.data,p.words⟩

variable (frm : Frame d p₀ f l₀) (tab₀ : Tables e p₁ f' l₁)
    (rep : Replica D d p₀ f l₀ e p₁ f' l₁)
include frm tab₀ rep

omit tab₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.prior (l : D i v) (q : Link f' j v w) : mem w v := by
  obtain ⟨z,r,h⟩ := (rep.mirror l).mp q
  obtain ⟨_,u,m⟩ := rep.back l (frm.prior _ _ _ r).2
  exact rep.single u h ▸ m

omit tab₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Replica.capacity (l : D i v) (q : Link f' j v w) :
    ∃ c, Capacity f' l₁ w c ∧ Le j c := by
  obtain ⟨z,r,h⟩ := (rep.mirror l).mp q
  obtain ⟨c,g,t⟩ := frm.targets _ _ _ r
  refine ⟨_,?_,t⟩
  rcases g with ⟨k,o,_,b,n⟩|⟨k,b⟩
  · exact .inl ⟨rep.kind h k,o,_,rep.size h b,n⟩
  exact .inr ⟨rep.kind h k,rep.size h b⟩

theorem Replica.path (l : D i v) (q : Link f' j v w) : Trace (lookup p₁) v w := by
  obtain ⟨y,k,m⟩ := (rep.mirror l).mp q
  refine (frm.path _ _ _ k).lift s frm.tree.inside (rep.ends l).1 frm.tree.low
    rep.low tab₀.tree.low rep.single l m ?_
  intro a b c _ r _ _ p
  obtain ⟨_,x,y⟩ := rep.parent p r
  exact ⟨_,x,.edge y⟩

omit tab₀ in
theorem Replica.meets (l : D i v) (q : Link f' j v w) : Meets f' j v w := by
  intro k a b
  obtain ⟨y,t,m⟩ := (rep.mirror l).mp q
  have c : Internal (Link f k) d :=
    fun _ _ j h => frm.tree.ord.1 _ j _ (frm.prior _ _ _ h).2
  refine (frm.chains _ _ _ t _ a b).lift s c (rep.ends l).1 (link_low s _ _)
    rep.low (link_low s _ _) rep.single l m ?_
  intro u z w _ r _ _ p
  obtain ⟨_,x,_⟩ := rep.back p (frm.prior _ _ _ r).2
  exact ⟨_,x,.edge ((rep.mirror p).mpr ⟨_,r,x⟩)⟩

#print axioms Replica.meets
#print axioms Replica.path
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
