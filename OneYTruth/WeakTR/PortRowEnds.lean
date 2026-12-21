import OneYTruth.WeakTR.PortRedAbsorb

/-! §4.2. A row chain can stop at a non-real letter or at the exact height of a column, with distinct and unique outcomes. -/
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

def Halt (f i x : Obj A) := ∀ j, ¬Link f i x j
def HasPlace (f i x : Obj A) := ∃ w z, lookup f x w ∧ AtPos w i z
def LowStop (f i y : Obj A) := ∃ x, Trace (Link f i) y x ∧ Halt f i x ∧ HasPlace f i x
def Peak (f i y x : Obj A) := Trace (Link f i) y x ∧ HeightAt f x i

theorem halt_low (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Halt (p τ) (q τ) (l τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact ((link_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) h1)).neg)

theorem place_low (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) :
    Defined B Γ (fun τ => HasPlace (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B))))
      (pos_def s (h1.comp (m2.ground B)) (i₀.comp ((m1.trans m2).ground B)) h2)))

theorem lowStop_low (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (y₀ : Shown B Γ l) :
    Defined B Γ (fun τ => LowStop (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (trace_link_def s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) (y₀.comp (m1.ground B)) h1)
      (Defined.and (halt_low s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)
      (place_low s (f₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1))))

theorem peak_low (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (y₀ : Shown B Γ l) (x₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Peak (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (trace_link_def s f₀ i₀ y₀ x₀)
    (heightAt_def s f₀ x₀ i₀))


variable (src : Frame d p₀ f l₀)
include src

theorem halt_eq (ny : mem y d) (p : Trace (Link f i) y x) (a : Halt f i x)
    (q : Trace (Link f i) y z) (b : Halt f i z) : x = z := by
  have r : Trace (Link f i) x z := by
    refine p.induct s (S:=fun j => Trace (Link f i) j z) (src.inside i) ny
      (fun j => trace_link_def s (.const _ _) (.const _ _) j (.const _ _)) q ?_
    intro u v n h t
    exact t.tail s (src.inside i) n (link_low s _ _) (src.words.single i) h
      (by rintro rfl; exact b _ h)
  exact (r.first s (src.inside i) (p.inside ny (src.inside i)) (link_low s _ _)).resolve_right
    (fun ⟨_,h,_⟩ => a _ h)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem missing_top (h : HeightAt f x i) : ¬HasPlace f i x := by
  obtain ⟨_,_,⟨_,p,u⟩,t⟩ := h
  rintro ⟨_,_,q,_,_,a⟩
  obtain rfl := src.full.single p q
  exact opposite u.finish (u.span a).2 t.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem halt_top (h : HeightAt f x i) : Halt f i x := by
  rintro j ⟨_,p,a⟩
  exact missing_top src h ⟨_,_,p,a⟩

theorem Peak.unique (n : mem y d) (p : Peak f i y x) (q : Peak f i y z) : x = z :=
  halt_eq s src n p.1 (halt_top src p.2) q.1 (halt_top src q.2)

theorem LowStop.off (n : mem y d) (p : LowStop f i y) (q : Peak f i y z) : False := by
  obtain ⟨_,t,h,r⟩ := p
  obtain rfl := halt_eq s src n t h q.1 (halt_top src q.2)
  exact missing_top src q.2 r

#print axioms LowStop.off
#print axioms Peak.unique

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
