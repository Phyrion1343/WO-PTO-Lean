import OneYTruth.WeakTR.PortTreePrefix

/-! Partial sums are increasing. A tail of smaller powers stays below the original final jump. -/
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

omit [Nonempty R] in
theorem from_cut (q : Wide S) (size₀ : mem d (omega A)) (l : Le i d) (base₀ : S i)
    (next : ∀ j v, mem j d → Le i j → mem v (omega A) → Register.Later j v → S j → S v) :
    S d := by
  let P j := Le i j → S j
  have t : Wide P := fun a => (le_def s (.const _ i) a).imp (q a)
  refine across s (S:=P) t size₀ ?_ ?_ l
  · intro z
    rwa [← z.resolve_left (SetTree.zero _ _)]
  intro j v m n p ih u
  rcases u with a|rfl
  · exact next _ _ m (p.2 _ a) n p (ih (p.2 _ a))
  exact base₀

theorem Tally.traverse (r : Tally op R₀ d f) (size₀ : mem d (omega A))
    (u : Wide S) (l : Le i d) (a₀ : lookup f i a) (b₀ : lookup f d b) (base₀ : S a)
    (next : ∀ j x y, mem j d → Le i j → Jump op R₀ j x y → S x → S y) :
    S b := by
  let P j := ∃ x, lookup f j x ∧ S x
  have t : Wide P := by
    intro X Γ j v
    refine exObj s ?_
    intro Y Δ π m y z
    exact (Defined.arithmetic s ((Expr.const _ f).entry (v.comp (m.ground B)) z)).and (u z)
  have h : P d := by
    refine from_cut s (S:=P) t size₀ l ⟨_,a₀,base₀⟩ ?_
    rintro j v m n w p ⟨_,x,b⟩
    obtain ⟨_,k,g⟩ := r.next _ _ m w p _ x
    exact ⟨_,k,next _ _ _ m n g b⟩
  obtain ⟨_,k,g⟩ := h
  exact r.unique k b₀ ▸ g

theorem Tally.constant (r : Tally op R₀ d f) (size₀ : mem d (omega A))
    (l : Le i d) (a₀ : lookup f i a) (b₀ : lookup f d b)
    (empty₀ : ∀ j, mem j d → Le i j → ∀ x, ¬ R₀ j x) : a = b := by
  refine r.traverse s (S:=fun z => a = z) size₀
    (fun z => Defined.arithmetic s ((Expr.const _ a).eq z)) l a₀ b₀ rfl ?_
  intro j x y m n t h
  exact h.trans (t.resolve_right (fun ⟨_,r,_⟩ => empty₀ _ m n _ r)).2

variable (bank₀ : Bank op T (zero A) cap) (valid : Valid R₀ d T)
    (size₀ : mem d (omega A)) (r₀ : Tally op R₀ d f)
include bank₀ valid size₀ r₀

theorem Tally.mono (l : Le i d) (a₀ : lookup f i a) (b₀ : lookup f d b) : Le a b := by
  refine r₀.traverse s (S:=fun z => Le a z) size₀ (fun z => le_def s (.const _ _) z)
    l a₀ b₀ (.inr rfl) ?_
  rintro j x y m _ (⟨_,rfl⟩|⟨_,r,t⟩) h
  · exact h
  have b := (bank₀.rule _ (valid.small m r) _ _).mp t
  exact .inl (h.up b.1 b.2.1)

theorem Tally.smaller (l : Le i d) (a₀ : lookup f i a) (b₀ : lookup f d b)
    (p : mem j T) (u : op j (pair a y))
    (lower : ∀ k, mem k d → Le i k → ∀ z, R₀ k z → mem z j) :
    mem b y := by
  have step := (bank₀.rule _ p _ _).mp u
  refine r₀.traverse s (S:=fun z => mem z y) size₀
    (fun z => Defined.arithmetic s (z.mem (.const _ _))) l a₀ b₀ step.2.1 ?_
  rintro k x z m n (⟨_,rfl⟩|⟨_,r,t⟩) h
  · exact h
  have c := valid.small m r
  exact step.inside (lower _ m n _ r) h ((bank₀.rule _ c _ _).mp t)
    (fun _ a => (bank₀.rule _ c _ _).mp a)

#print axioms Tally.smaller

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
