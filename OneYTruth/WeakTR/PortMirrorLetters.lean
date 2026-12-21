import OneYTruth.WeakTR.PortMirrorGraft

/-! The same private template contributes identical segments and corresponding internal addresses. -/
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
theorem Plain.alphabet (q : Plain w) : ClosedAlphabet w := by
  obtain ⟨_,_,_,_,f,⟨_,_,g⟩,j⟩ := q
  intro i x h
  exact (j.read.mp h).imp (f.2 _ _) (g _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ClosedAlphabet.plain (q : ClosedAlphabet w) (p : Bind D a w h z) :
    Transport Eq D w z := by
  rcases p with ⟨_,l⟩|⟨_,_,_,_,l,_⟩
  · exact l
  rcases q _ _ l.arity with ⟨_,x⟩|⟨_,_,x⟩
  · exact (Outside.ne (.inl rfl) _ x).elim
  exact (private_outer _ _ _ x.symm).elim

theorem Transport.retains (t : Transport Eq D w y) (len : Word (zero A) d w)
    (k : WRel D) (sg : Single D) (l : OnLetters D w) : Word (zero A) d y := by
  obtain ⟨_,n,r⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y)) k
    (unchanged len.finish).single sg len
  obtain rfl := moved_unique t r
  exact t.word len n (unchanged len.finish) sg l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.paired (a₀ : ClosedAlphabet w) (a₁ : Word (zero A) d w)
    (l : Transport Eq K w y) (r : Transport Eq L w z) (on₀ : OnLetters L w)
    (pair₀ : ∀ i j k, K i j → L i k → D j k)
    (in₀ : ∀ x, mem x z → mem x v) : Reflects D lib base y v := by
  intro m k x e
  obtain ⟨_,_,_,h,rfl,rfl,b⟩ := l.spec.mp e
  rcases a₀ _ _ ⟨_,_,h,(a₁.limits h).2.1,.inr rfl⟩ with ⟨_,rfl⟩|⟨_,_,rfl⟩
  · obtain ⟨_,q,rfl⟩ := b.real
    obtain ⟨_,p⟩ := on₀ _ _ _ h
    exact .inl ⟨_,_,rfl,pair₀ _ _ _ q p,fun _ a =>
      ⟨_,_,in₀ _ (r.spec.mpr ⟨_,_,_,h,rfl,rfl,.inl ⟨_,_,rfl,rfl,p⟩⟩),a⟩⟩
  obtain rfl := b.off (private_ne _ _)
  exact .inr (.inl ⟨_,_,rfl,in₀ _ (r.spec.mpr
    ⟨_,_,_,h,rfl,rfl,.inr ⟨private_ne _ _,rfl⟩⟩)⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Front.mapped (front : Front a w) (t : Transport Eq D w z)
    (on₀ : OnLetters D w) (off : OffRoot D) (pos : mem (zero A) a) :
    ∃ v, Address z a v ∧ v ≠ zero A := by
  obtain ⟨_,_,x,m⟩ := front.1.reads _ ⟨pos,.inr rfl⟩
  obtain ⟨_,rfl⟩ := front.2 _ _ ⟨_,_,m⟩
  obtain ⟨_,l⟩ := on₀ _ _ _ m.1
  exact ⟨_,Transport.send t l ⟨_,_,m⟩,off l⟩

#print axioms Transport.paired
#print axioms Transport.retains

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
