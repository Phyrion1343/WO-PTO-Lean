import OneYTruth.WeakTR.PortRightColdRead

/-! One predecessor suffices for every join in a genuine ordinary expansion. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

theorem tight_list (frm : Frame d p₀ f l₀) (hit : Link f r u x) (fin : mem r (omega A)) (n : mem c (omega A)) :
    ∃ t, ListAt f u x r c t ∧ ∀ k m, lookup t k m → Register.Later m r := by
  obtain ⟨_,p,g⟩ := hit
  obtain ⟨_,_,w⟩ := frm.words.2 _ _ p
  obtain ⟨_,_,g⟩ := g
  have l := w.span g
  have o := l.2.ord w.finish
  obtain ⟨m,m₀⟩ := precedes fin l.1
  have b : CutAt f u x r m := by
    refine ⟨m₀.1,?_,?_⟩
    · rcases at_zero (member_ord o m₀.1) with e|e
      · exact .inl (later_same (e.symm ▸ m₀) ⟨z_one A,fun _ => (SetTree.successor _ _ _).mp⟩
          o (numeral_ord _ _))
      exact .inr e
    intro i v
    obtain rfl := (show i = r from v.2.resolve_left (fun t =>
      opposite (member_ord o m₀.1) (m₀.2 _ t) v.1))
    exact ⟨_,p,_,_,g⟩
  obtain ⟨a,l⟩ := cuts s (zero A) (member_ord (omega_ord _) n)
  obtain ⟨b',q,t⟩ := Register.next_index n
  have p₀' : ∀ i, mem i a → mem i b' :=
    fun i h => ((l _).mp h).2.up (member_ord (omega_ord _) t) q.1
  let K : Class₂ A := fun _ j => j = m
  have low : WRel K := fun _ j => Defined.arithmetic s (j.eq (.const _ _))
  have o₀ : MapOn K a := fun _ _ => ⟨_,rfl,fun _ h => h⟩
  obtain ⟨t₀,_,e⟩ := Forest.graph s low (SmallSet.sub s (finite_num s t) p₀') o₀
  refine ⟨t₀,⟨n,?_,?_,?_⟩,?_⟩
  · intro z u
    obtain ⟨i,j,rfl,v,q'⟩ := (e _).mp u
    obtain rfl : j = m := q'
    exact ⟨_,_,rfl,(l _).mp v,b⟩
  · exact fun i v => ⟨_,e.get.mpr ⟨(l _).mpr v,rfl⟩⟩
  · exact fun i y z v w => Eq.trans (e.get.mp v).2 (Eq.symm (e.get.mp w).2)
  intro k j h
  exact (show j = m from (e.get.mp h).2).symm ▸ m₀

#print axioms tight_list

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
