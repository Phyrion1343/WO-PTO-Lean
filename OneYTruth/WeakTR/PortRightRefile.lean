import OneYTruth.WeakTR.PortRightEndMark

/-! Replace just the exposed receipt, dropping its entry if the reduced rank is zero. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

def Refile (J : Class₂ A) (x a e y v : Obj A) :=
  (y = x ∧ mem a e ∧ v = pair a e) ∨ (y ≠ x ∧ J y v)

omit [Nonempty N] [Nonempty R] in
theorem refile_low (v : WRel J) (x a e : Obj A) : WRel (Refile J x a e) := by
  intro X Γ p q h k
  exact (Defined.or (Defined.and (Defined.arithmetic s (h.eq (Expr.const _ x)))
      (Defined.and (Defined.arithmetic s ((Expr.const _ a).mem (Expr.const _ e)))
      (Defined.arithmetic s (k.eq ((Expr.const _ a).pair (Expr.const _ e))))))
    (Defined.and ((Defined.arithmetic s (h.eq (Expr.const _ x)))).neg
      (v h k)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem refile_single (v : Single J) : Single (Refile J x a e) := by
  rintro y b c (⟨r,_,rfl⟩|⟨r,h⟩) (⟨t,_,rfl⟩|⟨t,k⟩)
  · rfl
  · exact (t r).elim
  · exact (r t).elim
  exact v h k

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.reopen (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (n : StringAt ht₀ M ι₁ K x a e m) (cap : Le e (width ht₀ A M ι₁))
    (one : MarkAt l₁ i m) (same : ∀ j v, j ≠ i → MarkAt l₀ j v → MarkAt l₁ j v)
    (sn : Single (lookup l₁))
    (hold : ∀ {y b g w}, y ≠ x → Receipt ht₀ M ι₀ K y b g w → Le g a →
      Receipt ht₀ M ι₁ K y b g w) :
    Stock ht₀ M ι₁ K D (Refile J x a e) l₁ e := by
  have ae : Le a e := n.elim (fun r => .inr r.2) (fun r => .inl r.bounds.2.1)
  have oe := cap.ord (numeral_ord _ _)
  have oa := ae.ord oe
  have r := bd.mt.frm
  refine ⟨refile_single bd.stock.single,?_,?_,?_⟩
  · rintro y t (⟨rfl,b,rfl⟩|⟨ne,q⟩)
    · rcases n with ⟨_,z⟩|g
      · exact (SetTree.irrefl _ (z ▸ b)).elim
      exact ⟨_,_,_,_,rfl,v,one,g,.inr rfl⟩
    obtain ⟨b,g,j,w,rfl,d,h,t,_⟩ := bd.stock.read q
    have l := bd.last_mark s low p q (Ne.symm ne)
    have u : j ≠ i := fun k => ne (bd.mt.single (k ▸ d) v)
    exact ⟨_,_,_,_,rfl,d,same _ _ u h,hold ne t l,l.chain ae oe⟩
  · intro j y w d h ne
    by_cases b : j = i
    · subst j
      obtain rfl := bd.mt.single d v
      obtain rfl := h.unique sn one
      rcases n with ⟨r,_⟩|g
      · exact (ne r).elim
      exact ⟨_,.inl ⟨rfl,g.bounds.2.1,rfl⟩⟩
    obtain ⟨_,old⟩ := r.mark (bd.mt.ends d).1
    obtain rfl := h.unique sn (same _ _ b old)
    obtain ⟨_,j'⟩ := bd.stock.charge d old ne
    exact ⟨_,.inr ⟨fun e => b (bd.mt.inj (e ▸ d) v),j'⟩⟩
  intro y l t
  rcases SetTree.Build.compare _ _ (member_ord oe t) oa with q|q|q
  · obtain ⟨_,_,_,_,g,_⟩ := bd.stock.ticket p
    rcases bd.stock.cover l ((numeral_ord _ _).1 _ g.within _ q) with k|⟨z,b,g',k,i',t'⟩
    · exact .inl k
    have ne : z ≠ x := by
      intro f
      subst z
      obtain ⟨rfl,_⟩ := pair_split (bd.stock.single k p)
      exact opposite (member_ord oe t) i' q
    exact .inr ⟨_,_,_,.inr ⟨ne,k⟩,i',t'⟩
  · exact .inr ⟨_,_,_,.inl ⟨rfl,q ▸ t,rfl⟩,.inr q.symm,t⟩
  exact .inr ⟨_,_,_,.inl ⟨rfl,oe.1 _ t _ q,rfl⟩,.inl q,t⟩

#print axioms Board.reopen

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
