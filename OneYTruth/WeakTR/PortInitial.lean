import OneYTruth.WeakTR.PortProjection

/-! Code a finite spine by a row of the existing address-table format and verify the initial projection. -/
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


theorem code_row (w : WRel D) (u : Single D) (n : mem d (omega A))
    (c : ∀ i v, D i v → mem i d) : ∃ r, D = Image r (zero A) := by
  let J (i z : Obj A) := ∃ v, D i v ∧ z = pair (pair (zero A) i) v
  have k : WRel J := by
    intro X Γ i z x y
    refine exObj s ?_
    intro Y Δ π t v h
    let f := t.ground B
    exact (w (x.comp f) h).and (Defined.arithmetic s
      ((y.comp f).eq (((Expr.const _ (zero A)).pair (x.comp f)).pair h)))
  have y : Single J := by
    rintro _ _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    rw [u p q]
  obtain ⟨r,_,h⟩ := SmallSet.finite_image s (J:=J) k (fun _ _ _ a b => y a b)
    (finite_num s n)
  refine ⟨r,?_⟩
  funext i v
  apply propext
  rw [Image,lookup,SetTree.entry_iff,h]
  constructor
  · exact fun p => ⟨_,c i v p,_,p,rfl⟩
  rintro ⟨_,_,_,p,t⟩
  obtain ⟨m,rfl⟩ := pair_split t
  obtain rfl := (pair_split m).2
  exact p

theorem Projection.code (p : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁) :
    Project J scene g h a (Diagram e p₁ f' l₁) (Diagram d p₀ f l₀) := by
  obtain ⟨r,rfl⟩ := code_row s p.spine.low p.spine.single p.vis.size
    (fun _ _ v => (p.spine.ends v).1)
  exact ⟨_,_,_,_,_,_,_,_,r,rfl,rfl,p⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem stay_single (u : Obj A) : Single (Stay u) := by
  rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
  rfl

theorem initial_projection (frm : Frame d p₀ f l₀) :
    Projection J (Stay d) scene g h a d p₀ f l₀ d p₀ f l₀ := by
  have sp : Spine (Stay d) d p₀ d p₀ := by
    refine ⟨stay_low s _,stay_single _,?_,fun i t => ⟨_,t,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨q,rfl⟩
      exact ⟨q,q⟩
    · rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
      rfl
    rintro i _ _ ⟨m,rfl⟩
    exact ⟨fun p => ⟨_,p,frm.tree.inside _ _ m p,rfl⟩,by rintro ⟨_,p,_,rfl⟩; exact p⟩
  refine ⟨frm,frm,sp,fun i q => .inl ⟨_,q,rfl⟩,?_,?_,?_⟩
  · rintro i _ x y ⟨n,rfl⟩ p q
    obtain rfl := frm.full.single p q
    obtain ⟨_,_,v⟩ := frm.words.2 _ _ p
    refine unchanged_word v sp.single ?_
    intro a b k l
    have u : Link f b i k := ⟨_,p,_,_,l,(v.limits l).2.1,.inr rfl⟩
    exact ⟨frm.tree.ord.1 _ n _ (frm.prior _ _ _ u).2,rfl⟩
  · rintro _ _ _ ⟨_,rfl⟩ t
    exact t
  rintro _ _ _ _ ⟨_,rfl⟩ x y
  exact .inl ⟨x.unique frm.data.single y,
    fun v m t => t.not_visible s sp frm.tree frm.tree ⟨m,rfl⟩⟩

theorem initial_project (frm : Framed x) : Project J scene g h a x x := by
  obtain ⟨_,_,_,_,rfl,q⟩ := frm
  exact (initial_projection s q).code s

#print axioms initial_project

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
