import OneYTruth.WeakTR.PortRedSeries

/-! §6.2, (14). Construct the internal list of ordinary cuts used to pay for the red heat step. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}

def Times (F : N → Obj A) (n h : Obj A) :=
  ∀ i v, lookup h i v ↔ InPort i n ∧ Time F i v

theorem times (idx : Indexed F) (n : mem a (omega A)) :
    ∃ h, IsFinite h ∧ Times F a h ∧
      ∀ z, mem z h → ∃ i v, z = pair i v ∧ InPort i a ∧ Time F i v := by
  obtain ⟨d,l⟩ := cuts s (zero A) (member_ord (omega_ord _) n)
  obtain ⟨b,q,t⟩ := Register.next_index n
  have r : ∀ i, mem i d → mem i b :=
    fun i m => ((l _).mp m).2.up (member_ord (omega_ord _) t) q.1
  have p : MapOn (Time F) d :=
    fun i m => Time.total F ((omega_ord A).1 _ t _ (r i m))
  obtain ⟨h,k,e⟩ := Forest.graph s (time_low s idx) (SmallSet.sub s (finite_num s t) r) p
  refine ⟨_,k,fun i v => e.get.trans (and_congr_left' (l i)),?_⟩
  intro z m
  obtain ⟨_,_,eq,u,w⟩ := (e _).mp m
  exact ⟨_,_,eq,(l _).mp u,w⟩

variable (bank₀ : Bank op T b cap) (pos : mem m T)
    (ser : Series op m r F) (safe : ∀ n, mem (F n) cap)
include bank₀ pos ser safe

theorem red_seams (n : mem a (omega A)) (p : mem (zero A) r)
    (o : IsOrd bound) (above : mem cap bound)
    (full : ∀ j, InPort j bound → Link f j u x) :
    ∃ h, IsFinite h ∧ Times F a h ∧ ListAt f u x bound a h := by
  obtain ⟨h,k,t,l⟩ := times s ser.code n
  have cut (i v) (w : Time F i v) : CutAt f u x bound v := by
    have z := (w.above s bank₀ pos ser).down (w.ord ser) p
    obtain ⟨j,_,rfl⟩ := w
    refine ⟨o.1 _ above _ (safe j),.inr z,fun y a => full _ ⟨?_,a.2⟩⟩
    exact (a.2.ord o).1 _ a.1 _ z
  refine ⟨_,k,t,n,?_,?_,?_⟩
  · intro z r
    obtain ⟨_,_,eq,u,v⟩ := l _ r
    exact ⟨_,_,eq,u,cut _ _ v⟩
  · intro i v
    obtain ⟨_,r,_⟩ := Time.total F (Le.up v.2 (omega_ord _) n)
    exact ⟨_,(t _ _).mpr ⟨v,r⟩⟩
  intro i y z p q
  exact Time.single F ((t _ _).mp p).2 ((t _ _).mp q).2

#print axioms red_seams

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
