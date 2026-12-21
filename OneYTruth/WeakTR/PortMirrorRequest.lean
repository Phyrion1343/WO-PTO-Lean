import OneYTruth.WeakTR.PortMirrorBind

/-! Identifying private calls literally and isolating the live star slice. -/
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
theorem Reflects.special (rel : Reflects D t b f w)
    (p : Word (zero A) d f) (q : Word (zero A) d w)
    (in₀ : AtPos w j x) (n : ∀ i, x ≠ Addr i) :
    (∃ m k a r, Part f j m k (privateName a r) ∧ x = privateName a r ∧
      Part w j m k (privateName a r)) ∨
    (x = star A ∧ ∃ m k r, Part f j m k (privateName t r) ∧ OldSegment b w r m k) := by
  obtain ⟨_,_,v⟩ := id in₀
  obtain ⟨m,k,y,a⟩ := p.reads _ (q.span v)
  rcases rel _ _ _ a.1 with ⟨_,_,_,_,r⟩|⟨_,_,rfl,c⟩|⟨_,rfl,rfl,c⟩|⟨_,rfl,l⟩
  · exact (n _ (q.unique in₀ (r _ a.2))).elim
  · exact .inl ⟨_,_,_,_,a,q.unique in₀ ⟨_,_,c,a.2⟩,c,a.2⟩
  · obtain rfl := (first_le (Le.ord (q.span v).2 p.finish) a.2.1).same a.2.2
      (Le.ord (q.span v).2 p.finish)
    exact (n _ (q.unique in₀ c)).elim
  rcases (l.2.2.2.2.1 _ a.2 _).mp in₀ with h|h
  · exact (n _ h.2).elim
  exact .inr ⟨h.2,_,_,_,a,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.privateAt (rel : Reflects D t b f w)
    (p : Word (zero A) d f) (q : Word (zero A) d w)
    (in₀ : PrivateAt w j m v) : PrivateAt f j m v := by
  obtain ⟨_,⟨_,_,_,_,_,x,k,u,e⟩,a⟩ := in₀
  rcases Reflects.special rel p q ⟨_,_,x⟩ (private_ne _ _) with
    ⟨_,_,_,_,h,_,y⟩|⟨l,_⟩
  · obtain ⟨rfl,rfl,r⟩ := q.single _ _ _ _ _ _ _ y x
    have b := (pair_split r).2
    obtain ⟨rfl,rfl⟩ := pair_split b
    exact ⟨_,⟨_,_,_,_,_,h,k,u,e⟩,a⟩
  exact (private_outer _ _ _ l).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.external (rel : Reflects D t b f w)
    (p : Word (zero A) d f) (q : Word (zero A) d w)
    (in₀ : External J w j m v) :
    AtPos w j (star A) ∧ ∃ a k r, Part f j a k (privateName t r) ∧
      OldSegment b w r a k := by
  rcases in₀.1 with r|r
  · rcases Reflects.special rel p q r (Outside.ne (.inl rfl)) with
      ⟨_,_,_,_,_,e,_⟩|⟨l,_⟩
    · exact (private_outer _ _ _ e.symm).elim
    exact (tag₀₁ A (pair_split l).2).elim
  rcases Reflects.special rel p q r (Outside.ne (.inr (.inl rfl))) with
    ⟨_,_,_,_,_,e,_⟩|⟨_,l⟩
  · exact (private_outer _ _ _ e.symm).elim
  exact ⟨r,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.away (sf : Suffix D u d e) (pos : mem (zero A) u) :
    OffRoot D := by
  rintro _ _ t rfl
  exact sf.lower t pos

#print axioms Reflects.privateAt
#print axioms Reflects.external

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
