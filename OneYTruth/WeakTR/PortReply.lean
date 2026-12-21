import OneYTruth.WeakTR.PortSlice

/-! Every live choice has an answer in the frozen slice table. The catalogue and the full Y are taken from the scene before freezing. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

variable {lib good scene top key out u₀ v₀ : Obj A} {σ₀ σ₁ σ₂ σ₃ : X → Obj A}

variable (p₀ : Frozen K J b scene top good lib) (l₀ : Archive b good lib t)
  (w₀ : WordAt b d r e) (u₀' : Slice d r e m v j)
include p₀ l₀ w₀ u₀'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem pay_star (u : mem r j) (h : Le m k) (f : mem k j)
    (g : mem x scene) (t₀ : J k x) :
    ∃ a, lookup t (triple m v j) (replyB a k x) ∧
      (∀ i, Span m k i → (Le i a ↔ Le i r)) ∧ Answer b d r e m a k := by
  have w := u₀'.word w₀
  have k₀ : InPort k b :=
    ⟨h.down (member_ord w.right f) w.2.1,.inl (w.2.2.2.2.down w.1 f)⟩
  have y := (p₀.entries _ _).mpr ⟨k₀,g,t₀⟩
  have r₀ := u₀'.2.2.2
  have a₀ : mem v j := by
    rcases w.2.2.2.1 with l|l
    · exact l
    have z := (r₀.exact w₀.pivot ⟨u₀'.2.1,.inr rfl⟩).mp (.inr l.symm)
    exact (SetTree.irrefl _ (z.up w.right u)).elim
  obtain ⟨a,c,_⟩ := clip_exists w.pivot (member_ord w.right f) h
  have z : lookup t (triple m v j) (replyB a k x) := by
    apply (l₀.exact _ _).mpr
    exact query_iff.mpr ⟨w,u₀'.2.1,.inl ⟨a₀,k,a,x,h,f,c,y,rfl⟩⟩
  refine ⟨a,z,?_,?_⟩
  · intro i r
    exact (c.exact w.pivot r).trans
      (r₀.exact w₀.pivot ⟨r.1,.inl (r.2.up w.right f)⟩)
  obtain ⟨r',e',k',t'⟩ := decode l₀ w₀ u₀' z
  rcases t' with ⟨_,_,_,q⟩|⟨_,_,q⟩
  · exact (tag₀₁ A (pair_split q).1.symm).elim
  obtain ⟨rfl,rfl,_⟩ := triple_inj (pair_split q).2
  exact k'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem pay_root (u : Le j r) (h : Le m r') (p : Register.Later r' k)
    (f : Le k j) (g : mem y scene) (t₀ : ¬Bad (within K scene) y) :
    lookup t (triple m v j) (replyA r' y) ∧ Answer b d r e m r' b := by
  have w := u₀'.word w₀
  have n := (u₀'.2.2.2.exact w₀.pivot ⟨u₀'.2.1,.inr rfl⟩).mpr u
  have q := w.2.2.2.1.same n w.right
  have z := (p₀.states _).mpr ⟨g,t₀⟩
  refine ⟨(l₀.exact _ _).mpr (query_iff.mpr ⟨w,u₀'.2.1,.inr ⟨q,r',k,y,h,p,f,z,rfl⟩⟩),?_⟩
  exact ⟨u₀'.1,j,u₀'.2.1,u₀'.2.2.1,.inr ⟨u,rfl,k,f,p,h⟩⟩

#print axioms pay_star
#print axioms pay_root
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
