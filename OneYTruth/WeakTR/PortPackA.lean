import OneYTruth.WeakTR.PortStarPrivate

/-! Existence of the archived type A program, with a separate sealed word for every nonroot. -/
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


def WrapA (t h f i z : Obj A) :=
  (i = zero A ∧ z = h) ∨ (i ≠ zero A ∧ ∃ w, lookup f i w ∧ CoverStars t w z)

theorem wrapA_low (t₀ : Shown B Γ p) (h₀ : Shown B Γ q) (f₀ : Shown B Γ l) (i₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => WrapA (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (i₀.eq (Expr.const _ (zero A))))
      (Defined.arithmetic s (z₀.eq h₀)))
    (Defined.and ((Defined.arithmetic s (i₀.eq (Expr.const _ (zero A))))).neg
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
          (coverStars_low s (t₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))))))


theorem wrapA_map (frm : Frame d p₀ f l₀) (t h : Obj A) : MapOn (WrapA t h f) d := by
  intro i m
  by_cases zero₀ : i = zero A
  · exact ⟨h,.inl ⟨zero₀,rfl⟩,fun _ q => (q.resolve_right (fun k => k.1 zero₀)).2⟩
  obtain ⟨_,u⟩ := frm.word m
  obtain ⟨_,_,v⟩ := frm.words.2 _ _ u
  obtain ⟨_,_,w⟩ := cover_stars s v t
  refine ⟨_,.inr ⟨zero₀,_,u,w⟩,?_⟩
  intro y q
  obtain ⟨_,_,v,z⟩ := q.resolve_left (fun k => zero₀ k.1)
  obtain rfl := frm.full.single u v
  exact CoverStars.unique z w

def WrappedA (t b a r d p f l g : Obj A) :=
  Template a d p g l ∧ ∀ i w z, lookup f i w → lookup g i z →
    (i = zero A ∧ Sealed t a r b z ∧ Word (zero A) b z) ∨
    (i ≠ zero A ∧ CoverStars t w z ∧ StarMask t b w z ∧ ∃ c, Word (zero A) c w ∧ Word (zero A) c z)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WrappedA.make (h : WrappedA t b a r d p₀ f l₀ g) :
    MakeA t b a r (Diagram d p₀ f l₀) (Diagram d p₀ g l₀) := by
  refine ⟨_,_,_,_,_,rfl,rfl,h.1,?_⟩
  intro i w z p q
  rcases h.2 _ _ _ p q with ⟨e,l,_⟩|⟨e,_,l⟩
  · exact .inl ⟨e,l⟩
  exact .inr ⟨e,l⟩

theorem wrapA (n : WordAt b a r b) (save : Saves b (Diagram d p₀ f l₀))
    (simp₀ : SimpleWords f) (scope : LocalWords b f) (lab : OrdMarks d l₀) (t : Obj A) :
    ∃ g, WrappedA t b a r d p₀ f l₀ g := by
  have pure := Focused.unpack.mp save.focused
  obtain ⟨_,_,_,_,_,e,frm,root,lock,unique,_⟩ := save
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
  obtain ⟨h,word,head₀⟩ := sealed_word s n t
  have map := wrapA_map s frm t h
  obtain ⟨g,_,exact₀⟩ := graph s (D:=WrapA t h f)
    (fun i z => wrapA_low s (.const _ _) (.const _ _) (.const _ _) i z)
    (finite_num s frm.size) map
  have total := Exact.total exact₀ map
  have match₀ (i w z) (u : lookup f i w) (v : lookup g i z) :
      (i = zero A ∧ Sealed t a r b z ∧ Word (zero A) b z) ∨
      (i ≠ zero A ∧ CoverStars t w z ∧ StarMask t b w z ∧ ∃ c, Word (zero A) c w ∧ Word (zero A) c z) := by
    rcases ((Exact.get exact₀).mp v).2 with ⟨rfl,rfl⟩|⟨k,_,m,p⟩
    · exact .inl ⟨rfl,head₀,word⟩
    obtain rfl := frm.full.single m u
    obtain ⟨_,_,q⟩ := frm.words.2 _ _ m
    obtain ⟨_,l,r⟩ := cover_stars s q t
    obtain rfl := CoverStars.unique p r
    exact .inr ⟨k,p,CoverStars.mask p (scope _ _ m) l,_,q,l⟩
  have al : Aligned (HeadChange b t a r) d f g := by
    refine ⟨head_off _ _ _ _,frm.full,total,?_⟩
    intro i w z u v
    rcases match₀ _ _ _ u v with ⟨rfl,p,q⟩|⟨_,_,p,_,q,l⟩
    · obtain rfl := frm.full.single u root
      exact ⟨_,lock.1,q,p.headCompare lock n q⟩
    exact ⟨_,q,l,Facing.withHead (p.compare n.1)⟩
  refine ⟨_,⟨n.left,n.2.1,al.right_frame frm,?_⟩,match₀⟩
  intro i z v
  obtain ⟨_,u⟩ := frm.word (total.domain v)
  rcases match₀ _ _ _ u v with ⟨rfl,p,_⟩|⟨k,p,_,_,q,l⟩
  · obtain ⟨_,_,h⟩ := p.openRoot n
    exact ⟨.inr ⟨_,_,_,h⟩,fun _ => ⟨_,_,h⟩,lab⟩
  exact ⟨.inl (CoverStars.plain s p n.1 (scope _ _ u) (simp₀ _ _ u)
    (pure _ _ u k) (frm.initial s u) q l),fun m => (k (unique _ (total.domain v) m)).elim,lab⟩

#print axioms wrapA

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
