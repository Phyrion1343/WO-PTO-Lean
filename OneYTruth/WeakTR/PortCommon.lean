import OneYTruth.WeakTR.PortFirstLetter

/-! The common direct word is not changed by ordinary address replacement or by a choice of different seams. -/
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


def NoReal (w : Obj A) := ∀ i y, ¬ Address w i y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem NoReal.fixed (p : NoReal w) (q : Word (zero A) c w) :
    Transport Eq D w w := by
  have n {a b x} (m : mem (triple a b x) w) (i) : x ≠ Addr i := by
    rintro rfl
    exact p _ _ ⟨_,_,m,(q.limits m).2.1,.inr rfl⟩
  intro y
  constructor
  · intro h
    obtain ⟨_,_,_,rfl,_⟩ := q.bounded _ h
    exact ⟨_,h,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inr ⟨n h,rfl⟩⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l⟩
  rw [l.off (n m)]
  exact m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem NoReal.copy (p : NoReal w) (k : v = w ∨ RealFirst v)
    (q : Word (zero A) c v) (l : OnLetters D v) (h : Transport Eq D v z) :
    z = w ∨ RealFirst z := by
  rcases k with rfl|a
  · exact .inl (moved_unique h (p.fixed q))
  exact .inr (a.transport q l h)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.direct_word (o : Frame d p₀ f l₀) (q : lookup f (zero A) w) :
    NoReal w := fun _ _ h => SetTree.zero _ _ (o.prior _ _ _ ⟨_,q,h⟩).2

theorem Frame.realFirst (o : Frame d p₀ f l₀) (q : lookup f u v) (l : Link f j u x) :
    RealFirst v := by
  obtain ⟨_,_,z⟩ := o.words.2 _ _ q
  have y := (Link.address o.words q).mp l
  obtain ⟨_,_,g⟩ := y
  have n := z.span g
  have a := first_le (n.2.ord z.finish) n.1
  exact o.initial s q _ _ x ⟨_,_,g⟩ ⟨z_one _,a⟩

variable (base₀ : CommonRoot f w) (nr : NoReal w)
    (r₀ : AddressMap x u a b g e h) (step₀ : Input f d x u j a t)
include base₀ nr r₀ step₀

theorem Column.common (o : Frame d p₀ f l₀) (n : Le k a) (l : mem i u)
    (z₀ : Column f h t x u k i z) : z = w ∨ RealFirst z := by
  rcases z₀ with ⟨_,q⟩|⟨_,⟨_,_,p,y⟩|⟨rfl,k₁,m,r,q,_,_,_,_,p,v,c,_,y,u'⟩⟩
  · exact base₀ _ _ q
  · obtain ⟨_,_,v⟩ := o.words.2 _ _ p
    exact nr.copy (base₀ _ _ p) v (step₀.defined r₀ n (.inl l) p) y
  have le : Le k₁ a := .inl (n.down r₀.count r.1)
  obtain ⟨_,_,w₀⟩ := o.words.2 _ _ v
  obtain ⟨_,w₁,y'⟩ := step₀.shift s r₀ le (.inr rfl) v w₀
  obtain rfl := moved_unique y y'
  obtain ⟨_,_,b₀⟩ := (Link.address o.words v).mp step₀.pay
  have lm := Le.down (w₀.span b₀).2 w₀.finish (step₀.cuts.at_index q).2.1
  rcases at_zero (member_ord w₀.finish lm) with rfl|pos
  · obtain rfl := u'.first s w₁ c
    exact base₀ _ _ p
  obtain ⟨_,ad⟩ := (o.realFirst s v step₀.pay).transport w₀
    (step₀.defined r₀ le (.inr rfl) v) y
  exact .inr ⟨_,(u'.low w₁ c (.inl lm)
    ⟨z_one _,first_le (member_ord w₀.finish lm) pos⟩).mpr ad⟩

#print axioms Column.common

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
