import OneYTruth.WeakTR.PortQuery

/-! The private table is one set of pairs. It is deliberately independent of all future extensions of the two catalogues. -/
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

structure Archive (b good lib t : Obj A) : Prop where
  exact : ∀ key out, lookup t key out ↔ Query b good lib key out

variable (p₀ : Frozen K J b scene top good lib)
include p₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem port_inside (l : Le x b) : mem x scene :=
  l.elim (fun h => p₀.closed.trans _ p₀.top _ h) (fun e => e.symm ▸ p₀.top)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem query_inside (v : Query b good lib key out) :
    mem key scene ∧ mem out scene := by
  obtain ⟨m,r,j,rfl,w,mj,z⟩ := v
  have c := p₀.closed
  have u := port_inside p₀ w.2.2.2.2
  have p := c.trans _ u _ mj
  have l : mem r scene := w.2.2.2.1.elim
    (fun e => c.trans _ u _ e) (fun e => e.symm ▸ u)
  refine ⟨c.pair p (c.pair l u),?_⟩
  rcases z with ⟨_,k,v,x,q,h,f,t,rfl⟩|⟨rfl,v,k,y,q,h,f,t,rfl⟩
  · have vk := c.trans _ u _ h
    have x₀ := ((p₀.entries _ _).mp t).2.1
    have v₀ : mem v scene := by
      rcases f with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩
      · exact p
      · exact l
      exact vk
    exact c.pair (c.trans _ p₀.numbers _ (full _ _)) (c.pair v₀ (c.pair vk x₀))
  have v₀ := c.trans _ u _ (f.down w.right h.1)
  exact c.pair c.empty (c.pair v₀ (((p₀.states _).mp t).1))

theorem archive : ∃ t, Archive b good lib t := by
  obtain ⟨t,l⟩ := table s (J:=Query b good lib) (query_def s b good lib) scene scene
  refine ⟨t,⟨fun k v => (l k v).trans ⟨fun h => h.2.2,fun h => ?_⟩⟩⟩
  exact ⟨(query_inside p₀ h).1,(query_inside p₀ h).2,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem saved (r : mem y good) : mem y scene ∧ ¬Bad K y := by
  obtain ⟨q,t⟩ := (p₀.states _).mp r
  exact ⟨q,fun h => t ((p₀.agrees _ q).mp h)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem saved_after (r : mem y good) (e : ∀ x z, D x z → K x z) : ¬Bad D y :=
  fun p => (saved p₀ r).2 (p.mono e)

#print axioms archive
#print axioms saved_after
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
