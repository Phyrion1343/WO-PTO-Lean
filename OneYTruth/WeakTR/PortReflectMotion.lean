import OneYTruth.WeakTR.PortReflectJoin

/-! Common cut embeddings fix the old-name intervals below a hot pivot. -/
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
theorem CutsMap.still (p : CutsMap L d e) (o : IsOrd d) (n : InPort i d)
    (q : ∀ a, Le a i → L a a) : Place L d i i := by
  refine ⟨n,?_⟩
  intro a a' l k
  rcases SetTree.Build.compare _ _ (l.ord o) (Le.ord n.2 o) with t|t|t
  · obtain rfl := p.single (q _ (.inl t)) k
    exact ⟨Iff.rfl,Iff.rfl⟩
  · obtain rfl := p.single (q _ (.inr t)) k
    exact ⟨Iff.rfl,Iff.rfl⟩
  have h := p.lt l (q _ (.inr rfl)) k t
  obtain ⟨_,a₀,b₀⟩ := p.full _ l
  obtain rfl := p.single a₀ k
  exact ⟨iff_of_false (opposite (l.ord o) (.inl t))
    (opposite (b₀.ord p.finish) (.inl h)),iff_of_true (.inl t) (.inl h)⟩

def StillBelow (L : Class₂ A) (f : Obj A) :=
  ∀ a c x, mem (triple a c x) f → (∀ i, x ≠ Addr i) → ∀ i, Le i c → L i i

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StillBelow.stays (p : StillBelow L f) (v : Word (zero A) d f) : Stays L f :=
  fun _ _ _ h n => ⟨p _ _ _ h n _ (.inl (v.limits h).2.1),p _ _ _ h n _ (.inr rfl)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RealAbove.still (h : RealAbove f c) (p : Word (zero A) d f)
    (q : InPort c d) (g t : Obj A) : StillBelow (Raise c g t) f := by
  intro a b x v n i l
  have m := (p.limits v).2
  rcases SetTree.Build.compare _ _ (m.2.ord p.finish) (Le.ord q.2 p.finish) with a|a
  · exact .inl ⟨l.up (Le.ord q.2 p.finish) a,rfl⟩
  obtain ⟨_,u⟩ := h _ _ ⟨_,_,v,m.1,.inr rfl⟩ (a.symm.imp id Eq.symm)
  exact (n _ u).elim

variable {M E : Class₂ A}

structure ReflectMotion (D K M E L : Class₂ A) (d e f w : Obj A) : Prop where
  cuts : CutsMap L d e
  stays : StillBelow L f
  left : Single K
  right : Single M
  root : M (zero A) (zero A)
  off : ∀ i j, M i j → j = zero A → i = zero A
  onRaw : OnLetters M w
  square : ∀ i j i' j', D i j → K i i' → M j j' → E i' j'

variable (motion : ReflectMotion D K M E L d e f w)
    (src : Word (zero A) d f) (raw : Word (zero A) d w)
    (rw₀ : Transport L M w w')
include motion raw rw₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ReflectMotion.send (k : InPort i d) (fixed : ∀ a, Le a i → L a a)
    (t : Address w i x) : ∃ y, M x y ∧ Address w' i y := by
  obtain ⟨_,_,p,l⟩ := t
  obtain ⟨_,m⟩ := motion.onRaw _ _ _ p
  exact ⟨_,m,(rw₀.address raw (CutsMap.still motion.cuts raw.finish k fixed)
    motion.cuts).mpr ⟨_,⟨_,_,p,l⟩,m⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ReflectMotion.old (n : Span m k i) (l : InPort i d)
    (p : Live w (zero A) r m k) (fixed : ∀ a, Le a i → L a a)
    (v : Word (zero A) e w') :
    ∀ y, AtPos w' i y ↔ OldName (zero A) r i y := by
  have q : ∀ y, OldName (zero A) r i y → AtPos w' i y := by
    rintro y a
    obtain ⟨_,_,h⟩ := (p.2.1 _ n y).mpr a
    refine (rw₀.read raw (CutsMap.still motion.cuts raw.finish l fixed)
      motion.cuts).mpr ⟨_,⟨_,_,h⟩,?_⟩
    rcases a with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl ⟨_,_,rfl,rfl,motion.root⟩
    exact .inr ⟨Outside.ne (.inr (.inl rfl)),rfl⟩
  intro y
  refine ⟨?_,q _⟩
  intro h
  obtain ⟨_,a⟩ := raw.find l
  have m := (p.2.1 _ n _).mp a
  obtain rfl := v.unique (q _ m) h
  exact m

#print axioms ReflectMotion.old

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
