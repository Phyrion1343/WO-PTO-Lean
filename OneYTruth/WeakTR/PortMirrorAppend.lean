import OneYTruth.WeakTR.PortMirrorDivide

/-! One graft map for a common private answer, a frozen star answer or a new full issue. -/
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


def Joined (D K L : Class₂ A) (u i v : Obj A) :=
  (mem i u ∧ D i v) ∨ ∃ j, K j i ∧ L j v

theorem joined_low (p : WRel D) (q : WRel K) (r : WRel L) (u : Obj A) :
    WRel (Joined D K L u) := by
  intro X Γ i v a b
  refine (short_low s p u a b).or (exObj s ?_)
  intro Y Δ π m j t
  exact (q t (a.comp (m.ground B))).and (r t (b.comp (m.ground B)))

variable (sf : Suffix D b d d') (end₀ : D u u') (ord : IsOrd d) (ord' : IsOrd d')
    (left : Suffix K u r e) (right : Suffix L u' r e') (ito : IsOrd r)
    (le : Le u e) (le' : Le u' e') (oe : IsOrd e) (oe' : IsOrd e') (lim : Le b u')
include sf end₀ ord ord' left right ito le le' oe oe' lim

theorem Suffix.joined : Suffix (Joined D K L u) b e e' := by
  have a := member_ord ord (sf.into end₀).1
  have a' := member_ord ord' (sf.into end₀).2
  have low {i v j w y} (p : D i v) (m : mem i u) (t : K y j) (q : L y w) :
      mem i j ∧ mem v w :=
    ⟨(left.above t a oe).down (member_ord oe (left.into t).2) m,
     (right.above q a' oe').down (member_ord oe' (right.into q).2) ((sf.lt p end₀).mp m)⟩
  refine ⟨joined_low s sf.low left.low right.low _,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨m,p⟩|⟨_,p,q⟩) (⟨n,r⟩|⟨_,r,t⟩)
    · exact sf.single p r
    · exact (left.lower r m).elim
    · exact (left.lower p n).elim
    obtain rfl := left.injective ito p r
    exact right.single q t
  · rintro _ _ (⟨m,p⟩|⟨_,p,q⟩)
    · exact ⟨le.down oe m,le'.down oe' ((sf.lt p end₀).mp m)⟩
    exact ⟨(left.into p).2,(right.into q).2⟩
  · intro i m
    rcases left.cover _ m with n|⟨_,p⟩
    · obtain ⟨_,q⟩ := sf.total _ (ord.1 _ (sf.into end₀).1 _ n)
      exact ⟨_,.inl ⟨n,q⟩⟩
    obtain ⟨_,q⟩ := right.total _ (left.into p).1
    exact ⟨_,.inr ⟨_,p,q⟩⟩
  · rintro _ _ (⟨_,p⟩|⟨_,_,p⟩)
    · exact sf.lower p
    exact fun n => right.lower p (lim.down a' n)
  · intro i m
    rcases right.cover _ m with n|⟨_,p⟩
    · rcases sf.cover _ (ord'.1 _ (sf.into end₀).2 _ n) with y|⟨_,q⟩
      · exact .inl y
      exact .inr ⟨_,.inl ⟨(sf.lt q end₀).mpr n,q⟩⟩
    obtain ⟨_,q⟩ := left.total _ (right.into p).1
    exact .inr ⟨_,.inr ⟨_,q,p⟩⟩
  rintro i j v w (⟨m,p⟩|⟨_,p,q⟩) (⟨n,r⟩|⟨_,r,t⟩)
  · exact sf.lt p r
  · exact iff_of_true (low p m r t).1 (low p m r t).2
  · exact iff_of_false (fun z => left.lower p (a.1 _ n _ z))
      (fun z => right.lower q (a'.1 _ ((sf.lt r end₀).mp n) _ z))
  exact (left.lt p r).symm.trans (right.lt q t)

#print axioms Suffix.joined

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
