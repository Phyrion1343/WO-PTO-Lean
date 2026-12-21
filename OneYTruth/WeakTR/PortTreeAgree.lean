import OneYTruth.WeakTR.PortTreeMatch

/-! Order-matched lists of children have the same sum, including when their offsets differ. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable (bank₀ : Bank op T (zero A) cap) (ok : Valid R₀ d T)
    (nd : mem d (omega A)) (ne : mem e (omega A))
    (left₀ : Tally op R₀ d f) (right₀ : Tally op R₁ e g)
    (match₀ : Matches D R₀ R₁ d e)
include bank₀ ok nd ne left₀ right₀ match₀

theorem Matches.agree (a₀ : lookup f d a) (b₀ : lookup g e b) : a = b := by
  have o := member_ord (omega_ord _) nd
  have o' := member_ord (omega_ord _) ne
  let P i := ∀ v x y, Le v e → Cut D R₀ i v → lookup f i x → lookup g v y → x = y
  have low : Wide P := by
    intro X Γ i i₀
    exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (le_def s (h1.comp ((m2.trans m3).ground B)) (Expr.const _ e))
      (Defined.imp (matchedCut_low s (D:=D) (R₀:=R₀) match₀.low ok.low (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
      (Defined.imp (Defined.arithmetic s ((Expr.const _ f).entry (i₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B))))
      (Defined.imp (Defined.arithmetic s ((Expr.const _ g).entry (h1.comp ((m2.trans m3).ground B)) h3))
      (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))))
  have first : P (zero A) := by
    intro v x y l c p q
    obtain rfl := left₀.unique p left₀.first
    exact (right₀.cut l o').constant s (below_finite l ne)
      (at_zero (l.ord o')).symm right₀.first q
      (fun _ m _ _ t => match₀.begin c (l.down o' m) m t)
  have step : ∀ i j, mem i d → mem j (omega A) → Register.Later i j → P i → P j := by
    intro i j n m h ih v x y l c p q
    obtain ⟨u,w⟩ := left₀.at_cut s nd (.inl n)
    have move := left₀.steps h m n w p
    rcases move with ⟨t,rfl⟩|⟨z,r,t⟩
    · exact ih v _ _ l (Matches.previous (member_ord (omega_ord _) m) c h t) w q
    obtain ⟨v₀,k⟩ := match₀.left n r
    have vn := (match₀.ends k).2
    obtain ⟨u',p'⟩ := right₀.at_cut s ne (.inl vn)
    have same := ih _ _ _ (.inl vn) (match₀.at_point k) w p'
    subst u'
    have v₁ := (c _ _ _ k r).mp h.1
    obtain ⟨v',t',m'⟩ := Register.next_index (below_finite (.inl vn) ne)
    have cut := later_le t' (l.ord o') v₁ (member_ord (omega_ord _) m')
    obtain ⟨out₀,p₁,r'⟩ := right₀.next _ _ vn m' t' _ p'
    have step : Jump op R₀ i u out₀ := r'.congr (fun _ => (match₀.eq k).symm)
    obtain rfl := step.single bank₀ ok (b:=out₀) (c:=x) (.inr ⟨_,r,t⟩) n
    refine (right₀.cut l o').constant s (below_finite l ne) cut p₁ q ?_
    intro j' n' z' y' b'
    exact match₀.next_empty o k h c (l.down o' n') n'
      (z'.down (member_ord (l.ord o') n') t'.1) b'
  refine across s (S:=P) low nd first step e a b (.inr rfl) ?_ a₀ b₀
  exact fun _ _ _ t _ => iff_of_true (match₀.ends t).1 (match₀.ends t).2

omit left₀ right₀ in
theorem Matches.same (x₀ : Sum op R₀ d x) (y₀ : Sum op R₁ e y) : x = y := by
  obtain ⟨_,p,r⟩ := x₀
  obtain ⟨_,q,t⟩ := y₀
  exact match₀.agree s bank₀ ok nd ne p q r t

#print axioms Matches.same

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
