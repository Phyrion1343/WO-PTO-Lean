import OneYTruth.WeakTR.PortPathsLow

/-! The structural test is available to the weak recursion of §2.2. -/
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


def TreeTest (p d : Obj A) :=
  IsOrd d ∧ Single (lookup p) ∧
    (∀ i j, mem i d → lookup p i j → mem j i) ∧
    ∀ v x i, mem v d → lookup p v x → mem i v → mem x i → ∃ j, lookup p i j ∧ Le x j

def FrameTest (d p f l : Obj A) :=
  mem d (omega A) ∧ Entries p d ∧ TreeTest p d ∧ Total f d ∧ Total l d ∧ HasWords f d ∧
    Earlier f d ∧ Chains f ∧ Ancestral (lookup p) f ∧ Within f l ∧
    ∀ i, mem i d → Point (lookup p) d f l i

theorem exact_def (f₀ : Shown B Γ p) (d₀ : Shown B Γ q) (g₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Exact (lookup (p τ)) (q τ) (l τ)) := by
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
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (d₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3)))))))

theorem total_def (f₀ : Shown B Γ p) (d₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Total (p τ) (q τ)) := by
  exact (Defined.and (exact_def s f₀ d₀ f₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
            (by
              refine allObj s ?_
              intro X3 C3 π3 m3 v3 h3
              exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
                (Defined.arithmetic s (h3.eq (h2.comp (m3.ground B)))))))))))

theorem tree_test_def (p₀ : Shown B Γ p) (d₀ : Shown B Γ q) :
    Defined B Γ (fun τ => TreeTest (p τ) (q τ)) := by
  exact (Defined.and (Defined.arithmetic s (d₀.ordinal))
    (Defined.and (single_def s p₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
        (Defined.imp (Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (Defined.arithmetic s (h2.mem (h1.comp (m2.ground B)))))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((h3.comp ((m4.trans m5).ground B)).mem (d₀.comp ((m3.trans (m4.trans m5)).ground B))))
        (Defined.imp (Defined.arithmetic s ((p₀.comp ((m3.trans (m4.trans m5)).ground B)).entry (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B))))
        (Defined.imp (Defined.arithmetic s (h5.mem (h3.comp ((m4.trans m5).ground B))))
        (Defined.imp (Defined.arithmetic s ((h4.comp (m5.ground B)).mem h5))
        (by
          refine exObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.and (Defined.arithmetic s ((p₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).entry (h5.comp (m6.ground B)) h6))
            (le_def s (h4.comp ((m5.trans m6).ground B)) h6)))))))))))

theorem frame_test_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) :
    Defined B Γ (fun τ => FrameTest (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Defined.arithmetic s (d₀.mem (Expr.const _ (omega A))))
    (Defined.and (exact_def s p₀ d₀ p₀)
    (Defined.and (tree_test_def s p₀ d₀)
    (Defined.and (total_def s f₀ d₀)
    (Defined.and (total_def s l₀ d₀)
    (Defined.and (haswords_def s f₀ d₀)
    (Defined.and (earlier_def s f₀ d₀)
    (Defined.and (chains_def s f₀)
    (Defined.and (path_def s p₀ f₀)
    (Defined.and (within_def s f₀ l₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
        (point_def s (p₀.comp (m1.ground B)) (d₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1)))))))))))))


omit [Nonempty N] [Nonempty R] in
theorem tree_iff : TreeTest p₀ d ↔ Preorder (lookup p₀) d := by
  constructor
  · rintro ⟨o,k,y,z⟩
    have l : WRel (lookup p₀) :=
      fun i j => Defined.arithmetic s ((Expr.const _ p₀).entry i j)
    exact ⟨⟨o,l,k,y⟩,z⟩
  exact fun h => ⟨h.ord,h.single,h.back,h.interval⟩

omit [Nonempty N] [Nonempty R] in
theorem frame_iff : FrameTest d p₀ f l₀ ↔ Frame d p₀ f l₀ := by
  constructor
  · rintro ⟨n,p,o,t,u,w,h,c,a,v,y⟩
    exact ⟨n,p,(tree_iff s).mp o,t,u,w,h,c,a,v,y⟩
  intro h
  exact ⟨h.size,h.edges,(tree_iff s).mpr h.tree,h.full,h.data,h.words,h.prior,
    h.chains,h.path,h.targets,h.points⟩

theorem frame_low (r : Shown B Γ p) (t : Shown B Γ q) (w : Shown B Γ l) (v : Shown B Γ α) :
    Defined B Γ (fun z => Frame (p z) (q z) (l z) (α z)) :=
  (frame_test_def s r t w v).congr (fun _ => frame_iff s)

#print axioms frame_low
#print axioms frame_test_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
