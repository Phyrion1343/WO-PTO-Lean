import OneYTruth.WeakTR.Complement

/-! A nonempty class of counterexamples has no least stage if the real is progressive. -/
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

abbrev memberD := (bit 0 1).both (bit 0 3)
abbrev minCond := (bit 1 1).imp ((bit 1 3).imp arc.neg)
abbrev firstD := F.all .num 1 minCond
abbrev leastD := (bit 0 1).both ((bit 0 3).both firstD)
abbrev minLaw := (F.ex .num 0 memberD).imp (F.ex .num 0 leastD)

theorem Has.project (d : (E.link j i).Has w) (t : Travel w a D v f)
    (h : Safe w a σ) (l : 6 ≤ D) : ((E.map f).link j i).Has v := by
  rw [← Diagram.link_map]
  exact t.has d h.2.2.1.lt ((h.low l).low (by decide : 2 ≤ 13)) (by
    intro s g; rw [Diagram.link_map];exact le_rfl)

theorem recorded (h : σ.real 3 = complement P m X) (f : ℕ → ℕ) :
    (lift f σ).real 3 = complement P (f m) (X.map f) := by
  change (σ.real 3).map f = _
  rw [h,complement_map]

theorem least_contra (h : Safe w a σ) (b : minCond.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 18 w) (d : Owns P w σ true minCond)
    (u : ((Diagram.read σ).link (σ.num 1) (σ.num 0)).Has w)
    (y : (recv P (X.get (σ.num 1))).Has w)
    (z : Lock w a D 2 m) (e : X.ok m) (r : σ.real 3 = complement P m X) : Win P w := by
  have b₁ := depth_right b
  have b₂ := depth_right b₁
  apply d.fwd (Diagram.link_has.mp u).1 h c b
  intro v f t p g
  have h₁ := h.advance t
  have u₁ := u.project (.one t) h l
  apply Value.split (φ:=bit 1 3) h₁ p (depth_left b₁)
  · intro v₁ j t₁ p₁ x
    have h₂ := h₁.advance t₁
    apply (g.move h₁ b₁ t₁).fwd x h₂ p₁ b₁
    intro v₂ j₁ t₂ p₂ x₂
    have h₃ := h₂.advance t₂
    apply Owns.flipY (φ:=arc) x₂ h₃ p₂ b₂
    intro o q s k t₃
    have tr := ((Travel.one t₁).comp (.one t₂)).comp (.one s)
    have u₂ := u₁.project tr h₁ l
    rw [← Diagram.compose,← Diagram.compose] at u₂
    exact t₃.pack (h₃.advance s) k (neg_depth b₂) l (Diagram.link_has.mp u₂).2
  intro v₁ j t₁ p₁ x
  have q := y.miss_travel ((Travel.one t).comp (.one t₁)) h.2.2.1.lt ((h.low l).low (by decide))
  rw [← RealName.compose] at q
  change (recv P (((lift j (lift f σ)).real 3).get (σ.num 1))).Has v₁ at x
  rw [recorded (recorded r _) _] at x
  exact ((z.move t).move t₁).putMiss (p₁.lower (by decide))
    ((e.shift t.mono).shift t₁.mono) q x

theorem no_first (h : Safe w a σ) (b : firstD.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 23 w) (d : Owns P w σ true firstD)
    (p : (progressive P (Diagram.read σ) X).Has w)
    (y : (recv P (X.get (σ.num 0))).Has w)
    (z : Lock w a D 2 m) (e : X.ok m) (r : σ.real 3 = complement P m X) : Win P w := by
  apply prior_failure (read_ok h.1) (e.later z.earlier.le) h l c p y
  intro v f t q j u₁ y₁
  have h₁ := h.travel t
  apply (d.travel h b t).atNum h₁ q b j
  intro o g s k d₁
  have u₂ := u₁.project (.one s) h₁ l
  have y₂ := y₁.miss_travel (.one s) h₁.2.2.1.lt ((h₁.low l).low (by decide))
  apply least_contra ((h₁.advance s).num 1 j) (depth_body b) l k d₁ _ _
    ((z.travel t).move s) ((e.shift t.mono).shift s.mono) (recorded (recorded r _) _)
  · simp only [putN,update_self,update_of_ne (by decide : (0 : ℕ) ≠ 1)]; exact u₂
  simp only [putN,update_self]; exact y₂

#print axioms no_first

end

end Value

end Run

end OneY.WeakTR
