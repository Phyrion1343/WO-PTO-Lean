import OneYTruth.WeakTR.PortReadBack

/-! The bottom parent of an installed root is the parent of the issuer. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
    (tm₀ : Template a d' p₁ f' l₁) (add₀ : SumScale u d' g e)
include frm last₀ tm₀ add₀

omit last₀ [Nonempty R] [Nonempty N] in
theorem graft_single : Single (Graft p₀ p₁ u g) := by
  have sf := offset_suffix s add₀
  have tab := tm₀.2.2.1
  rintro v w z (⟨m,p⟩|⟨i,r,t⟩) (⟨n,q⟩|⟨j,h,k⟩)
  · exact frm.tree.single p q
  · exact (sf.lower h m).elim
  · exact (sf.lower r n).elim
  obtain rfl := sf.injective tab.tree.ord r h
  rcases t with ⟨a,b⟩|⟨_,a,b⟩ <;> rcases k with ⟨x,y⟩|⟨_,x,y⟩
  · exact frm.tree.single b y
  · exact (a _ x).elim
  · exact (x _ a).elim
  obtain rfl := tab.tree.single a x
  exact sf.single b y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem graft_back (p : Graft p₀ p₁ u g v w) : mem w v := by
  rcases p with ⟨q,k⟩|⟨_,q,⟨_,m⟩|⟨_,m,t⟩⟩
  · exact frm.tree.back (frm.tree.ord.1 _ last₀ _ q) k
  · exact (add₀.bound q).2.1.down (member_ord add₀.ord (add₀.bound q).2.2)
      (frm.tree.back last₀ m)
  exact (add₀.less t q).mpr (tm₀.2.2.1.tree.back (add₀.bound q).1 m)

theorem graft_tree : Preorder (Graft p₀ p₁ u g) e := by
  have sf := offset_suffix s add₀
  have tab := tm₀.2.2.1
  refine ⟨⟨add₀.ord,graftEdges_rel s _ _ _ _,graft_single s frm tm₀ add₀,
    fun _ _ _ p => graft_back frm last₀ tm₀ add₀ p⟩,?_⟩
  rintro v x i l (⟨n,p⟩|⟨j,q,⟨r,m⟩|⟨k,m,t⟩⟩) h b
  · obtain ⟨_,r,y⟩ := frm.tree.interval _ _ _ (frm.tree.ord.1 _ last₀ _ n) p h b
    exact ⟨_,.inl ⟨(member_ord frm.tree.ord last₀).1 _ n _ h,r⟩,y⟩
  · rcases sf.cover _ (add₀.ord.1 _ l _ h) with w|⟨y,w⟩
    · obtain ⟨_,r,y⟩ := frm.tree.interval _ _ _ last₀ m w b
      exact ⟨_,.inl ⟨w,r⟩,y⟩
    by_cases h : RootAt p₁ y
    · exact ⟨_,.inr ⟨_,w,.inl ⟨h,m⟩⟩,.inr rfl⟩
    obtain ⟨_,z⟩ : ∃ k, lookup p₁ y k := Classical.byContradiction (fun t => h (fun k a => t ⟨_,a⟩))
    obtain ⟨_,c⟩ := sf.total _ (tab.tree.inside _ _ (sf.into w).1 z)
    exact ⟨_,.inr ⟨_,w,.inr ⟨_,z,c⟩⟩,.inl ((add₀.bound c).2.1.down
      (member_ord add₀.ord (sf.into c).2) (frm.tree.back last₀ m))⟩
  obtain ⟨_,w⟩ := add₀.onto i (.inl ((add₀.bound t).2.1.up
    (member_ord add₀.ord (add₀.ord.1 _ l _ h)) b)) (add₀.ord.1 _ l _ h)
  obtain ⟨_,p,r⟩ := tab.tree.interval _ _ _ (sf.into q).1 m
    ((sf.lt w q).mpr h) ((sf.lt t w).mpr b)
  obtain ⟨_,z⟩ := sf.total _ (tab.tree.inside _ _ (sf.into w).1 p)
  refine ⟨_,.inr ⟨_,w,.inr ⟨_,p,z⟩⟩,?_⟩
  rcases r with r|rfl
  · exact .inl ((sf.lt t z).mp r)
  exact .inr (sf.single t z)

#print axioms graft_tree

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
