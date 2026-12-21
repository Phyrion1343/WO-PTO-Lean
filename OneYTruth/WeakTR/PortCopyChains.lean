import OneYTruth.WeakTR.PortCopyRows

/-! §1.3 preservation of (1) for every admissible seam list. This includes a shortened list without any uniform-seam hypothesis. -/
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

theorem Chains.restrict (h : Chains f) (p : HasWords f d) (c : Earlier f d)
    (o : IsOrd u) (a : mem x u) (q : Link f j x y) (l : mem (zero A) i) (r : mem i j) :
    Trace (BelowAt f u i) x y := by
  have low : Internal (Link f i) u :=
    fun _ _ m h => o.1 _ m _ (c _ _ _ h).2
  exact (h _ _ _ q _ l r).induct s (S:=Trace (BelowAt f u i) x) low a
    (fun x => trace_low s (p.row s c o i).low (.const _ _) x) (.refl _ _)
    (fun _ _ m e t => t.trans (.edge ⟨m,e⟩))

variable (r₀ : Repeated f f' g x u j a d)
include r₀

theorem Repeated.same_chain (l : Le k a) (n : mem y u) (p : Link f j' y z)
    (q : Image g k y v) (e : Image g k z w) : Meets f' j' v w := by
  intro i h t
  have o := member_ord (Link.pos r₀.words p).2 t
  exact (r₀.bridges s h o).path s l n
    (r₀.chains.restrict s r₀.words r₀.earlier r₀.ord n p h t) q e

theorem Repeated.start_chain (l : Le k a) (q : Image g k x v)
    (p : Link f' j' v w) : Meets f' j' v w := by
  have n := (r₀.earlier _ _ _ r₀.payment).2
  have high (h : Link f j' x w) : Meets f' j' v w :=
    r₀.same_chain s l n h q (r₀.fixed _ l _ (r₀.earlier _ _ _ h).2)
  rcases r₀.first _ l _ q with b|⟨k',m,y,mj,r⟩
  · exact high ((b _ _).mp p)
  rcases (r _ _).mp p with ⟨z,t,h,d'⟩|⟨_,h⟩
  · intro i a₀ b₀
    obtain ⟨_,e,u₀,f₀⟩ := r₀.chains.payer s r₀.words r₀.earlier r₀.ord h a₀ b₀
    have t₀ := (Link.pos r₀.words h).2
    have k₀ : Le k' a := .inl (l.down r₀.count y.1)
    obtain ⟨v',g₀⟩ := r₀.full _ k₀ _ u₀
    have z₀ := (r i v').mpr (.inl ⟨.inl (z.down (member_ord r₀.position mj) b₀),_,e,g₀⟩)
    exact (r₀.bridges s a₀ (member_ord t₀ b₀)).chain s k₀ u₀ f₀ g₀ d' z₀
  exact high h

theorem Repeated.preserves : Chains f' := by
  intro v w j' p
  obtain ⟨k,y,l,n,q⟩ := r₀.all _ _ _ p
  by_cases e : y = x
  · subst y
    exact r₀.start_chain s l q p
  obtain ⟨z,h,u⟩ := (r₀.same _ l _ _ n e q _ _).mp p
  exact r₀.same_chain s l n h q u

#print axioms Repeated.preserves
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
