import OneYTruth.WeakTR.Fresh

/-! Every instance of ordinary real comprehension has bounded cost. Only the free old store is captured by its declaration. -/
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

open Source.Book
variable {ρ : Env} {Γ H : Sheet} {S : Kind}

variable {m : ℕ}

def letter (P : Presentation) (σ : Store) (φ : Source.Form) (i m : ℕ) : RealName where
  get x := mail m (denote P (putN σ i x) φ)
  small _ := rfl

theorem letter_map (P : Presentation) (σ : Store) (φ : Source.Form) (i m : ℕ) (f) :
    (letter P σ φ i m).map f = letter P (lift f σ) φ i (f m) := by
  apply RealName.eq
  intro x
  simp only [RealName.map,letter,mail_map,denote_move,liftN]

theorem letter_ok (P : Presentation) (φ : Source.Form) (i : ℕ) (h : ready m σ) (l : m < x) :
    (letter P σ φ i m).ok x := by
  intro y
  constructor
  · intro f g t
    simp only [letter,mail_map,denote_move,liftN,t m l,h.agree (t.short l.le)]
  intro g t w i₀ _ d v f j u e _ r
  simp only [letter,mail_map] at d ⊢
  simp only [Here,mail,Value.ident,id_eq] at d ⊢
  rw [← Value.comp]
  exact ⟨(u (t l)).trans_le e,Here.move (A := (denote P (putN σ i y) φ).map g) d.2 (r _ (t l))⟩

def entered (P : Presentation) (σ : Store) (φ : Source.Form) (i j m y : ℕ) :=
  putN (putR σ j (letter P σ φ i m)) i y

theorem entered_map (P : Presentation) (σ : Store) (φ : Source.Form) (i j m y : ℕ) (f) :
    lift f (entered P σ φ i j m y) = entered P (lift f σ) φ i j (f m) y := by
  rw [entered,liftN,liftR,letter_map]; rfl

theorem entered_bit (P : Presentation) (σ : Store) (φ : Source.Form) (i j m y : ℕ) :
    denote P (entered P σ φ i j m y) (bit i j) = mail m (denote P (putN σ i y) φ) := by
  change (update σ.real j (letter P σ φ i m) j).get (update σ.num i y i) = _
  rw [update_self,update_self]; rfl

theorem entered_body (P : Presentation) (σ : Store) (l : Low φ) (e : ¬φ.free .set j)
    (i m y : ℕ) :
    denote P (entered P σ φ i j m y) φ = denote P (putN σ i y) φ :=
  fresh_set P l e (putN σ i y) (letter P σ φ i m)

theorem checkLetter (l : Low φ) (e : ¬φ.free .set j)
    (z : Lock w a D φ.shape.depth m) (h : Safe w a σ) (r : ready m σ)
    (c : Fuel a D 7 w) (b : ((bit i j).iff φ).shape.depth ≤ D)
    (d : Owns P w (entered P σ φ i j m y) false ((bit i j).iff φ)) : Win P w := by
  have u := (h.real j (letter_ok P φ i r z.earlier)).num i y
  apply Owns.iffN d u c b
  · intro v f t _ k s
    unfold Owns at k s
    rw [entered_map,entered_bit] at k
    rw [entered_map,entered_body _ _ l e] at s
    have v₁ := ((h.travel t).num i y).fits P false (φ:=φ) le_rfl
    exact (z.travel t).extract k ((label P φ).closed (σ:=putN (lift f σ) i y)
      (a:=f m) (r.move t.mono)) s v₁.2.2
  intro v f t q k s
  unfold Owns at k s
  rw [entered_map,entered_body _ _ l e] at k
  rw [entered_map,entered_bit] at s
  have v₁ := ((h.travel t).num i y).fits P true (φ:=φ) le_rfl
  exact (z.travel t).post q ((label P φ).closed (σ:=putN (lift f σ) i y)
    (a:=f m) (r.move t.mono)) v₁.2.1 v₁.2.2 k s

theorem suppliesSets (P : Presentation) (i j : ℕ) (l : Low φ) (e : ¬φ.free .set j) :
    Supplies P (F.compre i j φ) := by
  let p := (bit i j).iff φ
  let q := F.all .num i p
  refine ⟨12,max (F.compre i j φ).shape.depth (φ.shape.depth+1),?_⟩
  intro D b w a σ h c d
  have r : (F.all .set j q.neg).neg.shape.depth ≤ D := (le_max_left _ _).trans b
  have r₁ := neg_depth r
  have r₂ := depth_body r₁
  have r₃ := neg_depth r₂
  apply vacant h c (show φ.shape.depth < D from (le_max_right _ _).trans b)
  intro v m z u t s c₁
  have x := d.move h r s
  rw [Store.ident] at x
  apply Owns.flipN (φ:=F.all .set j q.neg) x u c₁ r
  intro v₁ f s₁ c₂ d₁
  have z₁ := z.move s₁
  have t₁ := t.move s₁.mono
  have u₁ := u.advance s₁
  have o := letter_ok P φ i t₁ z₁.earlier
  apply d₁.atReal u₁ c₂ r₁ _ o
  intro v₂ g s₂ c₃ d₂
  rw [letter_map] at d₂
  have z₂ := z₁.move s₂
  have t₂ := t₁.move s₂.mono
  have u₂ := u₁.advance s₂
  have u' := u₂.real j (letter_ok P φ i t₂ z₂.earlier)
  apply Owns.flipY (φ:=q) d₂ u' c₃ r₂
  intro v₃ f' s₃ c₄ d₃
  have u₃ := u₂.advance s₃
  apply Owns.denyNum (φ:=p) d₃ (u'.advance s₃) c₄ r₃
  intro v₄ g' s₄ c₅ y k
  rw [liftR,letter_map,liftR,letter_map] at k
  exact checkLetter l e ((z₂.move s₃).move s₄) (u₃.advance s₄)
    ((t₂.move s₃.mono).move s₄.mono) c₅ (depth_body r₃) k

#print axioms checkLetter
#print axioms suppliesSets

end

end Value

end Run

end OneY.WeakTR
