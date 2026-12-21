import OneYTruth.WeakTR.CompletePrefix

/-! Size-bounded installation of the next request in dependency order. -/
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

variable {e : Entry} {U : Service P D n}

theorem RecordAt.one (h : RecordAt U w a x σ j) (l : Lane w a x D e y)
    (d : Lanes w a y D N) (c : Fuel a D (k+max n 6) w)
    (next : ∀ {v a y τ}, Lanes v a y D N → RecordAt U v a y τ (j+1) →
      Fuel a D k v → Win P v) : Win P w := by
  by_cases b : ∃ r, eligible D r ∧ name r = j
  · obtain ⟨r,p,rfl⟩ := b
    cases r with
    | pick ρ S i φ =>
      have z := h.store.sub ρ
      have t := l.span z.1 z.2
      cases S with
      | ord => exact (p.1 rfl).elim
      | num =>
        apply chooseNum (P:=P) (n:=k) (i:=i) (φ:=φ) t p.2.2 (c.lower (by omega))
        intro v f m q r u
        have h₁ := h.travel m
        have l₁ := l.move m
        exact next (d.move m) (h₁.add l₁ p rfl (Prev.num _ _ r)
          ((h₁.store.up l₁).num _ _) (choose_N (ρ:=ρ) (σ:=lift f σ) u)) q
      | set =>
        apply chooseReal (P:=P) (n:=k) (i:=i) (φ:=φ) t p.2.2 (c.lower (by omega))
        intro v f m q X r u
        have h₁ := h.travel m
        have l₁ := l.move m
        exact next (d.move m) (h₁.add l₁ p rfl (Prev.real _ _ X)
          ((h₁.store.up l₁).real _ (RealName.sort.later r l₁.bound.lt.le))
          (choose_R (ρ:=ρ) (σ:=lift f σ) u)) q
    | «seal» ρ φ =>
      have z := h.store.sub ρ
      obtain ⟨Z,b,u⟩ := U.publish (φ:=φ) l z.1 z.2 p.1 p.2
      have s : satisfied U w a (putC σ (key ρ φ) Z) (.seal ρ φ) := by
        rw [satisfied,← (Prev.ord _ _ _).fixed (key_old ρ φ)]
        simp only [putC,update_self]; exact u
      exact next d (h.add l p rfl (Prev.ord _ _ _) ((h.store.up l).ord _ b) s) (c.lower (by omega))
    | sectionAt ρ φ i =>
      have z := h.store.sub ρ
      have s := h.built (.seal ρ φ) ⟨p.1,p.2⟩ (prior ρ φ i).1
      apply U.read l z.1 z.2 p.1 p.2 s (h.store.license (key ρ φ)) (σ.num i) k (c.lower (by omega))
      intro v f m q Z r u
      have h₁ := h.travel m
      have l₁ := l.move m
      exact next (d.move m) (h₁.add l₁ p rfl (Prev.ord _ _ Z)
        ((h₁.store.up l₁).ord _ r) (section_install (σ:=lift f σ) (ρ:=ρ) (i:=i) u)) q
  exact next d (h.skip l b) (c.lower (by omega))

#print axioms RecordAt.one

end

end Value

end Run

end OneY.WeakTR
