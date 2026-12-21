import OneYTruth.WeakTR.PortRightReplayStep

/-! Historical signatures for a whole basin, even when an unrelated sibling follows it. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T : ZeroY.Expr} {m i j a b : ℕ}

structure Panel (S T : ZeroY.Expr) (a b : ℕ) : Prop where
  base : a ≤ S.values.length
  size : S.values.length+b ≤ T.values.length
  sign : ∀ x, a ≤ x → x < S.values.length →
    signatureAt T (a+b) (x+b) = signatureAt S a x

theorem Panel.tail (p : Panel S T a b) (w : T.values.length = S.values.length+b) :
    Seed.SameTail S T a b := ⟨p.base,w,p.sign⟩

theorem of_tail (p : Seed.SameTail S T a b) : Panel S T a b :=
  ⟨p.base,p.size.ge,p.sign⟩

noncomputable def panelCheck (m i j a b : ℕ) :=
  a ≤ Script.width m i ∧ Script.width m i+b ≤ Script.width m j ∧ ∀ y < Script.width m i,
    (y < a ∨ atHeight m j (y+b) = atHeight m i y ∧ atTop m j (y+b) = atTop m i y ∧
      ∀ r < atHeight m i y, localRef (a+b) (atPar m j r (y+b)) = localRef a (atPar m i r y))

theorem panelCheck_iff {a b : ℕ} : panelCheck m i j a b ↔ Panel (expr m i) (expr m j) a b := by
  constructor
  · rintro ⟨l,v,e⟩
    refine ⟨l,v,?_⟩
    intro y k w
    change y < Script.width m i at w
    have z : y+b < Script.width m j := by omega
    obtain ⟨d,t,h⟩ := (e y w).resolve_left k.not_gt
    rw [atHeight_eq z,atHeight_eq w] at d
    rw [atTop_eq z,atTop_eq w] at t
    refine Prod.ext d (Prod.ext t ?_)
    funext r
    change localRef (a+b) (par (expr m j) r (y+b)) = localRef a (par (expr m i) r y)
    rcases lt_or_ge r (ht (expr m i) y) with p|p
    · rw [← atPar_eq z,← atPar_eq w]
      exact h r (by rw [atHeight_eq w];exact p)
    rw [no_above p,no_above (d.trans_le p)]
    rfl
  intro h
  refine ⟨h.base,h.size,?_⟩
  intro y w
  rcases lt_or_ge y a with l|l
  · exact .inl l
  have z : y+b < Script.width m j := (Nat.add_lt_add_right w b).trans_le h.size
  rw [atHeight_eq z,atHeight_eq w,atTop_eq z,atTop_eq w]
  refine .inr ⟨congrArg Prod.fst (h.sign _ l w),congrArg (fun x => x.2.1) (h.sign _ l w),?_⟩
  intro r _
  rw [atPar_eq z,atPar_eq w]
  exact congrArg (fun t => t.2.2 r) (h.sign _ l w)

variable {α : Type} [Primcodable α]
theorem panelCheck_pr {i j a b : α → ℕ} (m : ℕ) (u : Primrec i) (v : Primrec j)
    (d : Primrec a) (e : Primrec b) :
    PrimrecPred fun t => panelCheck m (i t) (j t) (a t) (b t) := by
  have w := (width_pr m).comp u
  have f := @Primrec.fst α ℕ _ _
  have z := @Primrec.snd α ℕ _ _
  have l := Primrec.nat_add.comp z (e.comp f)
  have h := (atHeight_pr m).comp (u.comp f) z
  refine (Primrec.nat_le.comp d w).and ((Primrec.nat_le.comp (Primrec.nat_add.comp w e)
    ((width_pr m).comp v)).and (all_lt_pr w ?_))
  refine (Primrec.nat_lt.comp z (d.comp f)).or
    ((Primrec.eq.comp ((atHeight_pr m).comp (v.comp f) l) h).and
      ((Primrec.eq.comp ((atTop_pr m).comp (v.comp f) l)
        ((atTop_pr m).comp (u.comp f) z)).and (all_lt_pr h ?_)))
  have r := @Primrec.fst (α × ℕ) ℕ _ _
  exact Primrec.eq.comp
    (clip_pr ((Primrec.nat_add.comp d e).comp (f.comp r))
      (atPar_pr m (v.comp (f.comp r)) Primrec.snd (l.comp r)))
    (clip_pr (d.comp (f.comp r)) (atPar_pr m (u.comp (f.comp r)) Primrec.snd (z.comp r)))

#print axioms panelCheck_iff
#print axioms panelCheck_pr

end

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
