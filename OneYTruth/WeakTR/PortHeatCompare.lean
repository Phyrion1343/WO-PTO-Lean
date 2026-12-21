import OneYTruth.WeakTR.PortHeating

/-! The same hot move works on the two compared words. The address at every raised position comes from the real cone. No external segment is moved. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.realAbove (h : Facing L f g) (n : OffReal L)
    (p : Word (zero A) d f) (q : Word (zero A) d g) :
    RealAbove f c ↔ RealAbove g c := by
  constructor
  · rintro v i x ⟨a,b,r⟩ l
    obtain ⟨z,u⟩ := p.find (q.span r)
    obtain ⟨y,rfl⟩ := v i z u l
    exact ⟨_,q.unique ⟨_,_,r⟩ ((h.address n p q).mp u)⟩
  rintro v i x ⟨a,b,r⟩ l
  obtain ⟨z,u⟩ := q.find (p.span r)
  obtain ⟨y,rfl⟩ := v i z u l
  exact ⟨_,p.unique ⟨_,_,r⟩ ((h.address n p q).mpr u)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.onLetters (h : Facing L f g) (n : OffReal L)
    (p : Word (zero A) d f) (q : Word (zero A) d g) (v : OnLetters K g) :
    OnLetters K f := by
  intro a b x w
  obtain ⟨_,_,l⟩ := (h.address n p q).mp
    (show Address f b x from ⟨_,_,w,(p.limits w).2.1,.inr rfl⟩)
  exact v _ _ _ l.1

theorem Facing.transfer (h : Facing L f g) (n : OffReal L)
    (p : Word (zero A) d f) (q : Word (zero A) d g) (v : OnLetters K g)
    (l : WRel K) (k : Single K) (r : WRel D) (o : CutsMap D d e)
    (a₀ : Stays D f) (b₀ : Stays D g) (m : Transport D K g g') :
    ∃ f', Word (zero A) e f' ∧ Transport D K f f' ∧ Facing L f' g' := by
  obtain ⟨f',w,u⟩ := Segments.transport s r l o.single k p
  exact ⟨_,u.word p w o k (h.onLetters n p q v),u,h.transport n u m o.single b₀ a₀ q⟩

theorem Facing.hot (h : Facing L f g) (n : OffReal L)
    (p : Word (zero A) d f) (q : Word (zero A) d g) (v : OnLetters K g)
    (l : WRel K) (k : Single K) (a₀ : RealAbove g c)
    (h₀ : Heating c d u g' t a b w) (j₀ : Raise c g' t d e)
    (m : Transport (Raise c g' t) K g w') :
    ∃ f', Word (zero A) e f' ∧ Transport (Raise c g' t) K f f' ∧ Facing L f' w' := by
  have r : WRel (Raise c g' t) := raise_low s c g' t
  exact h.transfer s n p q v l k r ((h₀.embeds j₀).cutsMap s r p.finish)
    (((h.realAbove n p q).mpr a₀).stays p h₀.pivot _ _) (a₀.stays q h₀.pivot _ _) m

theorem Facing.copy (h : Facing L f g) (n : OffReal L)
    (p : Word (zero A) d f) (q : Word (zero A) d g) (v : OnLetters K g)
    (l : WRel K) (k : Single K) (m : Transport Eq K g g') :
    ∃ f', Word (zero A) d f' ∧ Transport Eq K f f' ∧ Facing L f' g' :=
  h.transfer s n p q v l k (fun x y => Defined.arithmetic s (x.eq y)) (unchanged p.finish)
    (fun _ _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ _ _ _ => ⟨rfl,rfl⟩) m

#print axioms Facing.hot
#print axioms Facing.copy
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
