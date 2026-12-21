import OneYTruth.WeakTR.PortTransportLow

/-! §1.3. The actual column rule takes the previous copy's renamed payer prefix and the original payee suffix. Copy zero is unchanged. -/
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

def SeamWord (f h x u k m z : Obj A) :=
  ∃ w v y e, lookup f x w ∧ lookup f u v ∧ Word (zero A) e w ∧ Le m e ∧
    Transport Eq (Image h k) v y ∧ Splice y w m e z

def Column (f h l₀ x u k i z : Obj A) :=
  (k = zero A ∧ lookup f i z) ∨
  (mem (zero A) k ∧
    ((i ≠ x ∧ ∃ w, lookup f i w ∧ Transport Eq (Image h k) w z) ∨
      (i = x ∧ ∃ k' m, Register.Later k' k ∧ lookup l₀ k m ∧ SeamWord f h x u k' m z)))

theorem seamWord_low (f₀ : Shown B Γ p) (h₀ : Shown B Γ q) (x₀ : Shown B Γ l) (u₀ : Shown B Γ α) (k₀ : Shown B Γ β) (m₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => SeamWord (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B))))
      (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).entry (u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B))))
      (Defined.and (word_low s (Expr.const _ (zero A)) h4 (h1.comp ((m2.trans (m3.trans m4)).ground B)))
      (Defined.and (le_def s (m₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) h4)
      (Defined.and (shift_low s (h₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (k₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)))
      (splice_def s (h3.comp (m4.ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (m₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) h4 (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))

theorem column_low (f₀ : Shown B Γ p) (h₀ : Shown B Γ q) (a₀ : Shown B Γ l) (x₀ : Shown B Γ α) (u₀ : Shown B Γ β) (k₀ : Shown B Γ γ) (i₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Column (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (k₀.eq (Expr.const _ (zero A))))
      (Defined.arithmetic s (f₀.entry i₀ z₀)))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem k₀))
      (Defined.or (Defined.and ((Defined.arithmetic s (i₀.eq x₀))).neg
          (by
            refine exObj s ?_
            intro X1 C1 π1 m1 v1 h1
            exact (Defined.and (Defined.arithmetic s ((f₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) h1))
              (shift_low s (h₀.comp (m1.ground B)) (k₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B))))))
        (Defined.and (Defined.arithmetic s (i₀.eq x₀))
          (by
            refine exObj s ?_
            intro X2 C2 π2 m2 v2 h2
            refine exObj s ?_
            intro X3 C3 π3 m3 v3 h3
            exact (Defined.and (Register.later_def s (h2.comp (m3.ground B)) (k₀.comp ((m2.trans m3).ground B)))
              (Defined.and (Defined.arithmetic s ((a₀.comp ((m2.trans m3).ground B)).entry (k₀.comp ((m2.trans m3).ground B)) h3))
              (seamWord_low s (f₀.comp ((m2.trans m3).ground B)) (h₀.comp ((m2.trans m3).ground B)) (x₀.comp ((m2.trans m3).ground B)) (u₀.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (z₀.comp ((m2.trans m3).ground B))))))))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem word_length (p : Word (zero A) d f) (q : Word (zero A) e f) : d = e := by
  have le {d e : Obj A} (p : Word (zero A) d f) (q : Word (zero A) e f) : Le d e := by
    rcases at_zero p.finish with h|h
    · exact h ▸ q.order
    obtain ⟨_,_,_,v⟩ := p.reads d ⟨h,.inr rfl⟩
    exact (q.span v).2
  exact (le p q).same (le q p) q.finish

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SeamWord.unique (p : HasWords f d)
    (a : SeamWord f h x u k m v) (b : SeamWord f h x u k m w) : v = w := by
  obtain ⟨_,_,_,_,a₀,b₀,c,_,e,r⟩ := a
  obtain ⟨_,_,_,_,a₁,b₁,c',_,e',r'⟩ := b
  obtain rfl := p.1 _ _ _ a₀ a₁
  obtain rfl := p.1 _ _ _ b₀ b₁
  obtain rfl := word_length c c'
  obtain rfl := moved_unique e e'
  exact r.unique r'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Column.unique (p : HasWords f d) (q : ListAt f u x j a t)
    (l : Column f h t x u k i v) (r : Column f h t x u k i w) : v = w := by
  rcases l with ⟨eq,n⟩|⟨b,c⟩ <;> rcases r with ⟨rfl,g⟩|⟨y,z⟩
  · exact p.1 _ _ _ n g
  · exact (SetTree.irrefl _ (eq ▸ y)).elim
  · exact (SetTree.irrefl _ b).elim
  rcases c with ⟨l,_,d₀,f₀⟩|⟨l,_,_,a₀,u₀,m₀⟩ <;>
    rcases z with ⟨r,_,d₁,f₁⟩|⟨r,_,_,a₁,u₁,m₁⟩
  · obtain rfl := p.1 _ _ _ d₀ d₁
    exact moved_unique f₀ f₁
  · exact (l r).elim
  · exact (r l).elim
  obtain rfl := before_eq a₀ a₁
  obtain rfl := q.2.2.2 u₀ u₁
  exact m₀.unique p m₁

#print axioms Column.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
