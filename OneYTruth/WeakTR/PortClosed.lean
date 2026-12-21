import OneYTruth.WeakTR.PortActualCopy

/-! Closure of the frozen scene under finite word operations. All old letters, not just addresses, remain in their original namespace. -/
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

variable (cl : SetTree.Closed scene)
include cl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_graph (q : mem f scene) (p : lookup f x y) :
    mem x scene ∧ mem y scene :=
  parts cl (cl.trans _ q _ (SetTree.entry_iff.mp p))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_triple (p : mem (triple a b x) scene) :
    mem a scene ∧ mem b scene ∧ mem x scene :=
  ⟨(parts cl p).1,parts cl (parts cl p).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_word (p : mem f scene) (l : mem (triple a b x) f) :
    mem a scene ∧ mem b scene ∧ mem x scene :=
  in_triple cl (cl.trans _ p _ l)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_end (p : mem f scene) (w : Word (zero A) d f) : mem d scene := by
  rcases at_zero w.finish with h|h
  · exact h ▸ cl.empty
  obtain ⟨_,_,_,r⟩ := w.reads d ⟨h,.inr rfl⟩
  have u := (in_word cl p r.1).2.1
  exact r.2.2.elim (fun l => cl.trans _ u _ l) (fun l => l.symm ▸ u)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_restrict (p : mem f scene) (l : mem d scene) (q : mem e scene)
    (r : Restrict f d e g) (n : IsFinite g) : mem g scene := by
  refine cl.finite ?_ n
  intro z u
  obtain ⟨_,v,_,_,_,_,_,rfl,rfl,t,y,_⟩ := (r _).mp u
  obtain ⟨a,b,c⟩ := in_word cl p v
  exact cl.pair (t.2.2.elim (fun e => e.symm ▸ a) (fun e => e.symm ▸ l))
    (cl.pair (y.2.2.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ q)) c)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem in_join (p : mem f scene) (q : mem g scene) (r : Join f g h) (n : IsFinite h) :
    mem h scene := by
  refine cl.finite ?_ n
  intro z u
  exact ((r _).mp u).elim (cl.trans _ p _) (cl.trans _ q _)

theorem in_splice (p : mem f scene) (q : mem g scene)
    (u : Word (zero A) d f) (v : Word (zero A) e g) (l : Le m d) (n : Le m e)
    (w : Splice f g m e h) : mem h scene := by
  have t : Le (zero A) m := (at_zero (l.ord u.finish)).symm
  have e₀ := in_end cl q v
  have m₀ := n.elim (fun r => cl.trans _ e₀ _ r) (fun r => r.symm ▸ e₀)
  obtain ⟨a,b,c,j,k⟩ := w
  obtain ⟨_,y,o⟩ := restrict s u (.inr rfl) t l
  obtain ⟨_,z,r⟩ := restrict s v t n (.inr rfl)
  obtain rfl := o.unique c
  obtain rfl := r.unique j
  obtain ⟨_,h',x⟩ := join s y z
  obtain rfl := x.unique k
  exact in_join cl (in_restrict cl p cl.empty m₀ c y.finite)
    (in_restrict cl q m₀ e₀ j z.finite) k h'.finite

#print axioms in_splice
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
