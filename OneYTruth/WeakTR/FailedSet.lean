import OneYTruth.WeakTR.Minimum

/-! The least-element axiom applied to the stored complement of the progressive real. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

open Source.Book

theorem not_leastD (h : Safe w a σ) (b : leastD.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 30 w) (d : Owns P w σ true leastD)
    (p : (progressive P (Diagram.read σ) X).Has w)
    (z : Lock w a D 2 m) (e : X.ok m) (r : σ.real 3 = complement P m X) : Win P w := by
  apply d.bothY h c b
  intro v f t q _ d₁
  have h₁ := h.travel t
  have b₁ := (both_depth b).2
  apply d₁.bothY h₁ q b₁
  intro o g s k y a₁
  have u := t.comp s
  have z₀ := (z.travel t).travel s
  have e₀ := (e.shift t.mono).shift s.mono
  change (((lift g (lift f σ)).real 3).get (σ.num 0)).Has o at y
  rw [recorded (recorded r _) _] at y
  have h₂ := h₁.travel s
  apply z₀.getMiss k e₀ y
  intro v₁ j t₁ q₁ y₁
  have p₁ := p.progress_travel (u.comp (.one t₁)) h.2.2.1.lt ((h.low l).low (by decide))
  rw [← Diagram.compose,← Diagram.compose,← RealName.compose,← RealName.compose] at p₁
  exact no_first (h₂.advance t₁) (both_depth b₁).2 l q₁ (a₁.move h₂ (both_depth b₁).2 t₁)
    p₁ y₁ (z₀.move t₁) (e₀.shift t₁.mono) (recorded (recorded (recorded r _) _) _)

theorem no_set (h : Safe w a σ) (b : (F.ex .num 0 memberD).shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 10 w) (d : Owns P w σ false (F.ex .num 0 memberD))
    (u : ((σ.real 1).get i).Has w) (y : (recv P (X.get i)).Has w)
    (z : Lock w a D 2 m) (e : X.ok m) (r : σ.real 3 = complement P m X) : Win P w := by
  apply d.exclude h c b i
  intro v f t q b₁
  apply b₁.bothN ((h.travel t).num 0 i) q (ex_depth b)
  · intro o g s _ d₁
    have p := u.get_travel (t.comp s) h.2.2.1.lt ((h.low l).low (by decide))
    rw [← RealName.compose] at p
    change (recv P ((((σ.real 1).map f).map g).get (update σ.num 0 i 0))).Has o at d₁
    rw [update_self] at d₁
    exact d₁.send p
  intro o g s k d₁
  have p := y.miss_travel (t.comp s) h.2.2.1.lt ((h.low l).low (by decide))
  rw [← RealName.compose] at p
  change (recv P (((lift g (lift f σ)).real 3).get (update σ.num 0 i 0))).Has o at d₁
  rw [update_self,recorded (recorded r _) _] at d₁
  exact ((z.travel t).travel s).putMiss k ((e.shift t.mono).shift s.mono) p d₁

theorem failure (h : Safe w a σ) (b : minLaw.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 35 w) (d : Owns P w σ true minLaw)
    (p : (progressive P (Diagram.read σ) X).Has w)
    (u : ((σ.real 1).get i).Has w) (y : (recv P (X.get i)).Has w)
    (z : Lock w a D 2 m) (e : X.ok m) (r : σ.real 3 = complement P m X) : Win P w := by
  apply Value.split h c (depth_left b)
  · intro v f t q x
    have h₁ := h.advance t
    apply (d.move h b t).fwd x h₁ q b
    intro o g s k a₁
    apply a₁.witness (h₁.advance s) k (depth_right b)
    intro v₁ j t₁ q₁ i₁ y₁
    have u₀ := ((Travel.one t).comp (.one s)).comp t₁
    have p₁ := p.progress_travel u₀ h.2.2.1.lt ((h.low l).low (by decide))
    rw [← Diagram.compose,← Diagram.compose,← RealName.compose,← RealName.compose] at p₁
    exact not_leastD (((h₁.advance s).travel t₁).num 0 i₁)
      (ex_depth (depth_right b)) l q₁ y₁ p₁ (((z.move t).move s).travel t₁)
      (((e.shift t.mono).shift s.mono).shift t₁.mono) (recorded (recorded (recorded r _) _) _)
  intro v f t q x
  have l₀ := h.low l
  exact no_set (h.advance t) (depth_left b) l (q.lower (by decide)) x
    (u.get_travel (.one t) h.2.2.1.lt (l₀.low (by decide)))
    (y.miss_travel (.one t) h.2.2.1.lt (l₀.low (by decide)))
    (z.move t) (e.shift t.mono) (recorded r f)

#print axioms failure

end

end Value

end Run

end OneY.WeakTR
