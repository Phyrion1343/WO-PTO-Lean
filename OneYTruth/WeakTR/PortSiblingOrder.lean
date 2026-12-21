import OneYTruth.WeakTR.PortSiblings

/-! Sibling copies respect preorder even when an edge spans several complete copies. -/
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

variable (frm : Frame d p₀ f l₀) (tail₀ : Exposed d p₀ l₀ x m)
    (r₀ : AddressMap x d a b g e h)
include frm tail₀ r₀

omit frm tail₀ r₀ in
theorem sibling_def (p₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (v₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Sibling (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((h1.comp ((m2.trans m3).ground B)).pair (h2.comp (m3.ground B))) (v₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
      (im_low s (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) h3 (w₀.comp ((m1.trans (m2.trans m3)).ground B))))))


omit tail₀ in
theorem sibling_row : Row (Sibling p₀ g h) e :=
  ⟨member_ord (omega_ord _) r₀.size,fun i j => sibling_def s
    (.const _ _) (.const _ _) (.const _ _) i j,sibling_single frm r₀,
    fun _ _ _ l => sibling_back s frm r₀ l⟩

theorem sibling_far (q : lookup p₀ x y) (r : lookup g (pair k i) v)
    (l : mem y v) : ∃ z, Sibling p₀ g h v z ∧ Le y z := by
  obtain ⟨n,m,_⟩ := r₀.coordinates r
  have px := frm.tree.back r₀.first q
  have p := r₀.fixed n px
  have t : mem y i := by
    rcases SetTree.Build.compare _ _ (member_ord r₀.ord m)
      (member_ord r₀.ord (r₀.ord.1 _ r₀.first _ px)) with h|h|h
    · exact (opposite (member_ord (member_ord (omega_ord _) r₀.size)
        (r₀.bound s p)) (.inl (r₀.increasing s (r₀.origin s r) p h)) l).elim
    · subst i
      exact (SetTree.irrefl _ (r₀.single _ (r₀.origin s r) p ▸ l)).elim
    exact h
  obtain ⟨z,k₀,j⟩ : ∃ z, lookup p₀ i z ∧ Le y z := by
    rcases SetTree.Build.compare _ _ (member_ord r₀.ord m)
      (member_ord r₀.ord r₀.first) with h|rfl|h
    · exact frm.tree.interval _ _ _ r₀.first q h t
    · exact ⟨_,q,.inr rfl⟩
    obtain ⟨_,a,b⟩ := tail₀.child s frm m h
    exact ⟨_,a,.inl (b.down (member_ord r₀.ord (frm.tree.inside _ _ m a)) px)⟩
  obtain ⟨_,w⟩ := r₀.full n (frm.tree.inside _ _ m k₀)
  refine ⟨_,⟨_,_,_,r,k₀,w⟩,?_⟩
  rcases j with j|rfl
  · exact .inl (r₀.increasing s p w j)
  exact .inr (r₀.single _ p w)

theorem sibling_order : Preorder (Sibling p₀ g h) e := by
  refine ⟨sibling_row s frm r₀,?_⟩
  rintro _ _ i _ ⟨k,y,z,p,q,l⟩ m n
  obtain ⟨u,v,c⟩ := r₀.coordinates p
  rcases c with rfl|c
  · obtain rfl := r₀.single _ l (r₀.original s (frm.tree.inside _ _ v q))
    obtain ⟨_,a,b,c⟩ := r₀.between (r₀.initial s (frm.tree.inside _ _ v q)) p n m
    obtain ⟨_,r,t⟩ := frm.tree.interval _ _ _ v q c b
    exact ⟨_,⟨_,_,_,a,r,r₀.original s (frm.tree.inside _ _ (r₀.coordinates a).2.1 r)⟩,t⟩
  rcases c with c|c
  · obtain ⟨_,r,t⟩ := tail₀.child s frm v c
    obtain rfl := frm.tree.single q r
    obtain ⟨_,a,b,c⟩ := r₀.between (r₀.block l t) p n m
    obtain ⟨_,w,y⟩ := frm.tree.interval _ _ _ v q c b
    obtain ⟨_,z⟩ := r₀.full u (frm.tree.inside _ _ (r₀.coordinates a).2.1 w)
    refine ⟨_,⟨_,_,_,a,w,z⟩,?_⟩
    rcases y with j|rfl
    · exact .inl (r₀.increasing s l z j)
    exact .inr (r₀.single _ l z)
  subst y
  obtain rfl := r₀.single _ l (r₀.fixed u (frm.tree.back v q))
  obtain ⟨_,h⟩ := (r₀.pos.onto _).mp
    ((member_ord (omega_ord _) r₀.size).1 _ ((r₀.pos.onto _).mpr ⟨_,p⟩) _ m)
  obtain ⟨_,_,rfl,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain h)
  exact sibling_far s frm tail₀ r₀ q h n

#print axioms sibling_order
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
