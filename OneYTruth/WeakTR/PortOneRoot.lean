import OneYTruth.WeakTR.PortReduces

/-! A locked move cannot create a second direct root. At a seam the only zero-length prefix comes from port one. -/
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


def OneRoot (f : Obj A) := ∀ i z, lookup f i z → i ≠ zero A → RealFirst z
def Focused (x : Obj A) := ∃ d p f l, x = Diagram d p f l ∧ OneRoot f

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Focused.unpack : Focused (Diagram d p₀ f l₀) ↔ OneRoot f := by
  constructor
  · rintro ⟨_,_,_,_,h,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj h
    exact q
  exact fun q => ⟨_,_,_,_,rfl,q⟩

variable (pure : OneRoot f) (frm : Frame d p₀ f l₀)
include pure frm

variable (r₀ : AddressMap x u a b g e h) (step₀ : Input f d x u j a t)
include r₀ step₀
theorem Column.one (n : Le k a) (l : mem i u)
    (t₀ : lookup g (pair k i) v) (ne : v ≠ zero A)
    (lock : ¬(x = zero A ∧ j = tag₁ A))
    (z₀ : Column f h t x u k i z) : RealFirst z := by
  have fresh : k = zero A ∨ i ≠ x → i ≠ zero A := by
    rintro q rfl
    have b := (r₀.coordinates t₀).2.2
    have h : k = zero A := b.elim id fun p =>
      q.resolve_right (fun t => t (p.resolve_left (SetTree.zero _ _)).symm)
    subst k
    exact ne (r₀.pos.domain.single t₀ (r₀.initial s l))
  rcases z₀ with ⟨eq,q⟩|⟨_,⟨ne,_,p,y⟩|⟨rfl,k₁,m,r,q,_,_,_,_,p,v,c,_,y,u'⟩⟩
  · exact pure _ _ q (fresh (.inl eq))
  · obtain ⟨_,_,v⟩ := frm.words.2 _ _ p
    exact (pure _ _ p (fresh (.inr ne))).transport v (step₀.defined r₀ n (.inl l) p) y
  have le : Le k₁ a := .inl (n.down r₀.count r.1)
  obtain ⟨_,_,w₀⟩ := frm.words.2 _ _ v
  obtain ⟨_,w₁,y'⟩ := step₀.shift s r₀ le (.inr rfl) v w₀
  obtain rfl := moved_unique y y'
  obtain ⟨_,_,b₀⟩ := (Link.address frm.words v).mp step₀.pay
  have lm := Le.down (w₀.span b₀).2 w₀.finish (step₀.cuts.at_index q).2.1
  rcases at_zero (member_ord w₀.finish lm) with rfl|pos
  · obtain rfl := u'.first s w₁ c
    exact pure _ _ p (fun e => lock ⟨e,(step₀.cuts.at_index q).2.2.1.resolve_right (SetTree.irrefl _)⟩)
  obtain ⟨_,ad⟩ := (frm.realFirst s v step₀.pay).transport w₀
    (step₀.defined r₀ le (.inr rfl) v) y
  exact ⟨_,(u'.low w₁ c (.inl lm)
    ⟨z_one _,first_le (member_ord w₀.finish lm) pos⟩).mpr ad⟩


#print axioms Column.one

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
