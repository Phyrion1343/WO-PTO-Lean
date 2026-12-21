import OneYTruth.WeakTR.PortRenew

/-! The level of the formulas in §2.2. The copy layout is checked on its actual tile set, without quantifying over a class of all coordinate maps. -/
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

def Enumeration (b g e : Obj A) :=
  Graph.OnDomain (SetTree.V A) g b ∧ Graph.Onto (SetTree.V A) g e ∧
    ∀ x i, lookup g x i → ∀ j, mem j i ↔ ∃ y, mem y b ∧ Precedes y x ∧ lookup g y j

theorem enum_low (b₀ : Shown B Γ p) (g₀ : Shown B Γ q) (e₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Enumeration (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s (g₀.domain b₀))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (Defined.arithmetic s (h1.mem (e₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry h2 (h1.comp (m2.ground B)))))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4))
        (by
          refine allObj s ?_
          intro X5 C5 π5 m5 v5 h5
          exact (Defined.iff (Defined.arithmetic s (h5.mem (h4.comp (m5.ground B))))
            (by
              refine exObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.and (Defined.arithmetic s (h6.mem (b₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))))
                (Defined.and (before_low s A h6 (h3.comp ((m4.trans (m5.trans m6)).ground B)))
                (Defined.arithmetic s ((g₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).entry h6 (h5.comp (m6.ground B)))))))))))))


def Packed (x u a d g e h : Obj A) :=
  mem u (omega A) ∧ mem a (omega A) ∧ mem x u ∧
  (∀ z, mem z d ↔ Tile x u a z) ∧ Enumeration d g e ∧ mem e (omega A) ∧
  ∀ k i v, Image h k i v ↔ Le k a ∧ mem i u ∧ ShiftTo g x k i v

theorem packed_low (x₀ : Shown B Γ p) (u₀ : Shown B Γ q) (a₀ : Shown B Γ l) (d₀ : Shown B Γ α) (g₀ : Shown B Γ β) (e₀ : Shown B Γ γ) (h₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Packed (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (Defined.arithmetic s (u₀.mem (Expr.const _ (omega A))))
    (Defined.and (Defined.arithmetic s (a₀.mem (Expr.const _ (omega A))))
    (Defined.and (Defined.arithmetic s (x₀.mem u₀))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (Defined.arithmetic s (h1.mem (d₀.comp (m1.ground B))))
        (tile_def s (x₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) (a₀.comp (m1.ground B)) h1)))
    (Defined.and (enum_low s d₀ g₀ e₀)
    (Defined.and (Defined.arithmetic s (e₀.mem (Expr.const _ (omega A))))
    (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.iff (im_low s (h₀.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
        (Defined.and (le_def s (h2.comp ((m3.trans m4).ground B)) (a₀.comp ((m2.trans (m3.trans m4)).ground B)))
          (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).mem (u₀.comp ((m2.trans (m3.trans m4)).ground B))))
          (shift_def s (g₀.comp ((m2.trans (m3.trans m4)).ground B)) (x₀.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)))))))))))

theorem packed_iff : Packed x u a d g e h ↔ AddressMap x u a d g e h := by
  constructor
  · rintro ⟨p,n,m,t,⟨l,v,y⟩,w,q⟩
    obtain ⟨b,c₀,r⟩ := Register.next_index n
    obtain ⟨f,s₀⟩ := rows s b u
    have o := member_ord (omega_ord A) r
    have c := ordered_product s o (member_ord (omega_ord _) p) s₀
    refine ⟨⟨p,n,m,t,Ordered.suborder c ?_,⟨l,v,y⟩,w⟩,q⟩
    intro z i
    obtain ⟨k,j,rfl,l,r,_⟩ := (t _).mp i
    exact (s₀ _).mpr ⟨_,_,rfl,(before_mem c₀ o _).mpr l,r⟩
  intro v
  exact ⟨v.old,v.copies,v.first,v.tiles,⟨v.pos.domain,v.pos.onto,v.pos.predecessors⟩,v.size,v.eq⟩

#print axioms packed_iff
#print axioms packed_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
