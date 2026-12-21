import OneYTruth.WeakTR.PortTruncate

/-! The δ action writes only to the actual bottom parent. -/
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


def DeltaAt (p l u m i z : Obj A) :=
  ∃ k n, lookup l i (pair k n) ∧ ((lookup p u i ∧ z = pair k m) ∨
    (¬lookup p u i ∧ z = pair k n))

def DeltaLabels (p l u m g : Obj A) := Exact (DeltaAt p l u m) u g

def Delta (p f l u m z : Obj A) :=
  ∃ q v w, z = Diagram u q v w ∧ Exact (lookup p) u q ∧
    Exact (lookup f) u v ∧ DeltaLabels p l u m w

theorem deltaAt_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (u₀ : Shown B Γ l) (m₀ : Shown B Γ α) (i₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => DeltaAt (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((l₀.comp ((m1.trans m2).ground B)).entry (i₀.comp ((m1.trans m2).ground B)) ((h1.comp (m2.ground B)).pair h2)))
      (Defined.or (Defined.and (Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (u₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B))))
          (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair (m₀.comp ((m1.trans m2).ground B))))))
        (Defined.and ((Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (u₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B))))).neg
          (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))))))

theorem deltaLabels_def (p₀ : Shown B Γ p) (l₀ : Shown B Γ q) (u₀ : Shown B Γ l) (m₀ : Shown B Γ α) (g₀ : Shown B Γ β) :
    Defined B Γ (fun τ => DeltaLabels (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (g₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (u₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (deltaAt_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (m₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))

theorem delta_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (m₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Delta (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans m3)).ground B)).eq ((u₀.comp ((m1.trans (m2.trans m3)).ground B)).pair ((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)))))
      (Defined.and (exact_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
      (Defined.and (exact_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
      (deltaLabels_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (m₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)))))


theorem deltaAt_rel (p l u m : Obj A) : WRel (DeltaAt p l u m) :=
  fun i z => deltaAt_def s (.const _ _) (.const _ _) (.const _ _) (.const _ _) i z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem deltaMap (frm : Frame d p₀ f l₀) (q : mem u d) (m : Obj A) :
    MapOn (DeltaAt p₀ l₀ u m) u := by
  intro i h
  obtain ⟨_,_,t⟩ := frm.mark (frm.tree.ord.1 _ q _ h)
  by_cases y : lookup p₀ u i
  · refine ⟨_,⟨_,_,t,.inl ⟨y,rfl⟩⟩,?_⟩
    rintro _ ⟨_,_,k,⟨_,rfl⟩|⟨p,_⟩⟩
    · rw [(pair_split (frm.data.single k t)).1]
    exact (p y).elim
  refine ⟨_,⟨_,_,t,.inr ⟨y,rfl⟩⟩,?_⟩
  rintro _ ⟨_,_,k,⟨p,_⟩|⟨_,rfl⟩⟩
  · exact (y p).elim
  exact frm.data.single k t

#print axioms deltaMap
#print axioms delta_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
