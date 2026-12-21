import OneYTruth.WeakTR.PortStaticWords

/-! The visible word invariant is preserved by all three static moves. -/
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

omit [Nonempty R] in
theorem AddressMap.keep_zero (p : AddressMap x d a b g e h)
    (lock : x = zero A → a = zero A) (n : Le k a) : Image h k (zero A) (zero A) := by
  rcases at_zero (member_ord p.ord p.first) with u|u
  · have m : Le k (zero A) := lock u.symm ▸ n
    obtain rfl := m.resolve_left (SetTree.zero A _)
    exact p.original s (u.symm ▸ p.first)
  exact p.fixed n u

theorem Calm.divide (c₀ : Calm f l₀)
    (lock : x = zero A → a = zero A) (q : Divide d p₀ f l₀ x m a z) :
    CalmState z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,k,_,p,lab⟩ := q
  have sm := (packed_iff s).mp k
  apply CalmState.unpack.mpr
  constructor
  · rintro ⟨_,u⟩
    obtain ⟨_,_,_,_,r,t,b⟩ := lab.2 _ _ u
    obtain rfl := sm.origin_eq s (sm.origin s r) (sm.keep_zero s lock (sm.coordinates r).1)
    rcases b with ⟨_,b⟩|⟨_,_,_,b⟩ <;> obtain ⟨rfl,_⟩ := pair_split b <;> exact c₀.1 ⟨_,t⟩
  intro v z t ne
  obtain ⟨_,b,i,_,g,l,c⟩ := (Exact.get p).mp t
  have n := (sm.coordinates g).1
  have keep := sm.keep_zero s lock n
  refine (c₀.2 _ _ l ?_).moves c keep (sm.single _)
  rintro rfl
  exact ne (sm.single _ (sm.origin s g) keep)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Calm.trim (q : Calm f l₀) (v : mem (zero A) u)
    (p : Exact (lookup f) u f') (l : TrimLabels p₀ l₀ u m l₁) : Calm f' l₁ :=
  ⟨fun t => q.1 ((l.kind v).mpr t),fun _ _ h => q.2 _ _ (p.get.mp h).2⟩

theorem CalmState.step (q : CalmState x) (t : StaticMove x y) : CalmState y := by
  obtain ⟨_,_,_,_,rfl,c₀⟩ := q
  obtain ⟨_,frm,r⟩ := StaticMove.unpack.mp t
  rcases r with ⟨_,_,_,l,k⟩|⟨u,tip,n,k⟩
  · exact c₀.divide s l k
  have v := (at_zero (member_ord frm.tree.ord tip.1.1)).resolve_left (Ne.symm n)
  rcases k with ⟨_,_,_,rfl,_,p,m⟩|⟨_,_,_,_,rfl,_,p,m⟩
  · exact CalmState.unpack.mpr (c₀.trim (p₀:=zero A) v p (.inl ⟨rfl,m⟩))
  exact CalmState.unpack.mpr (c₀.trim v p (.inr m))

theorem calmState_low (x₀ : Shown B Γ p) :
    Defined B Γ (fun τ => CalmState (p τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (Defined.and ((kind_def s h4 (Expr.const _ (zero A)) (Expr.const _ (normal A)))).neg
      (by
        refine allObj s ?_
        intro X5 C5 π5 m5 v5 h5
        refine allObj s ?_
        intro X6 C6 π6 m6 v6 h6
        exact (Defined.imp (Defined.arithmetic s ((h3.comp ((m4.trans (m5.trans m6)).ground B)).entry (h5.comp (m6.ground B)) h6))
          (Defined.imp ((Defined.arithmetic s ((h5.comp (m6.ground B)).eq (Expr.const _ (zero A))))).neg
          (by
            refine allObj s ?_
            intro X7 C7 π7 m7 v7 h7
            refine allObj s ?_
            intro X8 C8 π8 m8 v8 h8
            exact (Defined.imp (pos_def s (h6.comp ((m7.trans m8).ground B)) (h7.comp (m8.ground B)) h8)
              (Defined.arithmetic s (h8.eq ((Expr.const _ (zero A)).pair (Expr.const _ (zero A)))))))))))))

#print axioms CalmState.step
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
