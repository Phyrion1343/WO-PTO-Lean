import OneYTruth.WeakTR.PortMirrorShared

/-! Retaining the lower slice when the physical and frozen upper cuts differ. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.retain (q : Reflects D t b f w)
    (p : Word (zero A) d f) (o : IsOrd b) (l : Le e d)
    (cut : Restrict f c e g)
    (add : ∀ m k x i j, mem (triple m k x) w → (∀ y, x ≠ Addr y) →
      Intersection m k c e i j → mem (triple i j x) z)
    (keep : ∀ i, Span c e i → ∀ y, AtPos z i y ↔ AtPos w i y)
    (left : mem (zero A) c → (∃ y, Address z c y) ∧ ¬Address z c (zero A)) :
    Reflects D t b g z := by
  intro u v x a
  obtain ⟨m,k,h,i⟩ := cut.spec.mp a
  have h₀ := (p.limits h).2.2.ord p.finish
  have e₀ := l.ord p.finish
  rcases q _ _ _ h with ⟨j,y,rfl,n,r⟩|⟨t',r,rfl,r₀⟩|⟨rfl,rfl,rfl,r₀⟩|⟨r,rfl,g₀,g₁,g₂,r₀⟩
  · exact .inl ⟨_,_,rfl,n,fun _ s => (keep _ (i.new e₀ s) _).mpr (r _ (i.old h₀ s))⟩
  · exact .inr (.inl ⟨_,_,rfl,add _ _ _ _ _ r₀ (private_ne _ _) i⟩)
  · have t₀ := i.old h₀ (i:=v) ⟨i.2.2,.inr rfl⟩
    have eq := t₀.2.same (first_le (t₀.2.ord h₀) t₀.1) h₀
    subst v
    have eq := ((SetTree.successor _ _ _).mp i.2.2).resolve_left (SetTree.zero _ _)
    subst u
    exact .inr (.inr (.inl ⟨rfl,rfl,rfl,(keep _ (i.new e₀ ⟨z_one _,.inr rfl⟩) _).mpr r₀⟩))
  exact .inr (.inr (.inr ⟨_,rfl,g₀,g₁,i.2.1.1.chain g₂ o,
    r₀.left_cover h₀ i.2.1.1 i.2.2 i.1 (fun _ s => keep _ (between e₀ (.inr rfl)
      i.2.1.2.1 s)) left⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Restrict.lower_keep (q : Word (zero A) d w) (l : Le e a)
    (n : Le a d) (r : Restrict w c a g) (p : ∃ y, Address w e y)
    (h : mem (triple m k x) w) (ne : ∀ y, x ≠ Addr y)
    (i : Intersection m k c e u v) : mem (triple u v x) g := by
  have ko := (q.limits h).2.2.ord q.finish
  have eo := l.ord (n.ord q.finish)
  have me := i.1.1.up (i.2.1.2.1.ord eo) i.2.2
  have mk := i.2.1.2.1.down eo me
  have ke : Le k e := by
    obtain ⟨y,p⟩ := p
    rcases SetTree.Build.compare _ _ ko eo with t|t|t
    · exact .inl t
    · exact .inr t
    exact (ne y (q.unique ⟨_,_,h,mk,.inl t⟩ p)).elim
  have eq := i.2.1.1.same (i.2.1.greatest (.inr rfl) ke) ko
  subst v
  exact r.spec.mpr ⟨_,_,h,i.1,⟨.inr rfl,ke.chain l (n.ord q.finish),.inl rfl⟩,i.2.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OldSegment.shorten (p : OldSegment base h' r m k)
    (o : IsOrd base) (n : Le a k) (t : Clip r m a v) (l : Le m a) :
    OldSegment base h' v m a := by
  obtain ⟨b,c,d,y⟩ := p
  have z := n.chain d o
  have v₀ := (t.valid l).2
  exact ⟨v₀.ord (z.ord o),v₀.chain z o,z,y.1,
    fun _ q _ => old_name_at y.2.1 (d.ord o) (.inr rfl) n q b t,y.2.2⟩

#print axioms Reflects.retain
#print axioms Restrict.lower_keep
#print axioms OldSegment.shorten

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
