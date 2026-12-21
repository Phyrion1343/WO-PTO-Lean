import OneYTruth.WeakTR.PortRehangSeams

/-! The first column of (7) is the exception. Its word is exactly (6), with a prefix read from the actual payer. Its bottom father is the actual previous bottom father of the payer. -/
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

variable {t' : Obj A}

variable (p₀' : Rehang u a a' b b' g g' e e' h h')
    (data₀ : Input f d (zero A) u j a t) (data₁ : Input f d (zero A) u j a' t')
    (z₀ : Exact (ValueAt f g h t (zero A) u) e W₀)
    (z₁ : Exact (ValueAt f g' h' t' (zero A) u) e' W₁)
    (del : Tail t t')
include p₀' data₀ data₁ z₀ z₁

omit p₀' data₀ data₁ z₀ z₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem later_one (A : Numbers B) : Register.Later (zero A) (tag₁ A) :=
  ⟨z_one A,fun _ => (SetTree.successor _ _ _).mp⟩

omit data₀ data₁ z₀ z₁ [Nonempty R] in
theorem Rehang.first_column (l : Hang g g' (zero A) z) :
    lookup g (pair (tag₁ A) (zero A)) z := by
  obtain ⟨k,k',i,t,y,v⟩ := l
  obtain ⟨rfl,rfl⟩ := pair_split (p₀'.small.pos.injective p₀'.small.order y
    (p₀'.small.initial s p₀'.small.first))
  have o := (p₀'.large.coordinates v).1.ord p₀'.large.count
  obtain rfl := later_same t (later_one A) o (member_ord (omega_ord _) (full _ _))
  exact v

omit data₁ z₁ [Nonempty R] in
theorem Rehang.first_word (l : Hang g g' (zero A) z)
    (h₀ : lookup t (tag₁ A) m) (p : lookup W₀ z w)
    (r : lookup f (zero A) v) (y : lookup f u w') (o : Word (zero A) c v) :
    Splice w' v m c w := by
  have g₀ := p₀'.first_column s l
  obtain ⟨_,_,q,b,v',w₀,t,c',k,i₀,t₀,_,u,v₀⟩ :=
    seam_at (z_one A) ((assembled p₀'.large z₀ g₀).mp p)
  obtain rfl := before_eq q (later_one A)
  obtain rfl := data₀.cuts.2.2.2 b h₀
  obtain rfl := data₀.words.1 _ _ _ r k
  obtain rfl := data₀.words.1 _ _ _ y i₀
  obtain rfl := word_length o t₀
  obtain ⟨_,_,x⟩ := data₀.words.2 _ _ i₀
  have e : Transport Eq (Image h (zero A)) w' w' := by
    apply unchanged_word x (p₀'.large.single _)
    intro a b j z
    exact p₀'.large.original s
      (data₀.prior _ _ _ ⟨_,i₀,_,_,z,(x.limits z).2.1,.inr rfl⟩).2
  obtain rfl := moved_unique e u
  exact v₀

omit data₁ z₀ z₁ [Nonempty R] in
theorem Rehang.first_parent (l : Hang g g' (zero A) z)
    (p : Preorder K d) (q : K u y) : Bottom K g (zero A) u z y := by
  have g₀ := p₀'.first_column s l
  have n := p.back (data₀.prior _ _ _ data₀.pay).1 q
  exact ⟨_,_,g₀,.inr ⟨rfl,_,_,later_one A,q,p₀'.large.initial s n⟩⟩

#print axioms Rehang.first_word
#print axioms Rehang.first_parent
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
