import OneYTruth.WeakTR.PortDisplay

/-! Segment comparison permits arbitrary partitions of real runs but preserves each private table boundary. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem SameTail.refl (w : Obj A) : SameTail w w :=
  ⟨fun _ _ _ => id,fun _ _ _ _ => id⟩

theorem SameTail.join (a : SameTail f f') (b : SameTail g g') (p : Join f g w)
    (q : Join f' g' w') : SameTail w w' := by
  refine ⟨fun i r h l => p.read.mpr ((q.read.mp l).imp (a.1 _ _ h) (b.1 _ _ h)),?_⟩
  intro m k t z l
  exact (p _).mpr (((q _).mp l).imp (a.2 _ _ _ _) (b.2 _ _ _ _))

theorem SameTail.restrict (a : SameTail w w') (p : Word (zero A) d w)
    (q : Word (zero A) d' w') (r : Restrict w m k f) (t : Restrict w' m k f')
    (o : IsOrd k) : SameTail f f' := by
  constructor
  · intro i v out h
    obtain ⟨n,b⟩ := (t.at_pos q o).mp h
    exact (r.at_pos p o).mpr ⟨n,a.1 _ _ out b⟩
  intro b c y z l
  obtain ⟨_,_,h,g⟩ := t.spec.mp l
  exact r.spec.mpr ⟨_,_,a.2 _ _ _ _ h,g⟩

theorem SameTail.moved (t : Transport Eq D w w') : SameTail w w' := by
  refine ⟨fun _ _ h => Transport.outside t h,?_⟩
  intro a b x y p
  obtain ⟨_,_,_,q,rfl,rfl,h⟩ := t.spec.mp p
  rcases h with ⟨_,_,_,e,_⟩|⟨_,e⟩
  · exact (private_ne _ _ _ e).elim
  rw [e]
  exact q

theorem SameTail.forward (t : Transport Eq D w w') : SameTail w' w := by
  constructor
  · rintro i x n ⟨_,_,h,k⟩
    exact ⟨_,_,t.spec.mpr ⟨_,_,_,h,rfl,rfl,.inr ⟨n.ne,rfl⟩⟩,k⟩
  intro a b x y h
  exact t.spec.mpr ⟨_,_,_,h,rfl,rfl,.inr ⟨private_ne _ _,rfl⟩⟩

theorem SameTail.trans (a : SameTail f g) (b : SameTail g h) : SameTail f h :=
  ⟨fun _ _ k p => a.1 _ _ k (b.1 _ _ k p),fun _ _ _ _ p => a.2 _ _ _ _ (b.2 _ _ _ _ p)⟩

theorem SameTail.splice (a : SameTail f f') (b : SameTail g g')
    (p : Word (zero A) d f) (q : Word (zero A) d' f')
    (r : Word (zero A) e g) (t : Word (zero A) e g') (o : IsOrd m)
    (l : Splice f g m e w) (v : Splice f' g' m e w') : SameTail w w' := by
  obtain ⟨_,_,p₀,q₀,j⟩ := l
  obtain ⟨_,_,p₁,q₁,k⟩ := v
  exact (a.restrict p q p₀ p₁ o).join (b.restrict r t q₀ q₁ r.finish) j k
end

#print axioms SameTail.splice
#print axioms SameTail.moved

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
