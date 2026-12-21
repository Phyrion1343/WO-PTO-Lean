import OneYTruth.WeakTR.SubtreeStep
import OneYTruth.WeakTR.FrameOrder

/-! Arithmetic reading of a paid second chip and its first-chip parent. Both parents are checked in the same state. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed
noncomputable def siblings (m i a x c : ℕ) :=
  c < width m i ∧ atTop m i c = 2 ∧ atPar m i 0 c = some x ∧
    atTop m i x = 2 ∧ atPar m i 0 x = some a

theorem siblings_iff {a x c : ℕ} : siblings m i a x c ↔
    c < width m i ∧ Front (expr m i) a x ∧ Second (expr m i) a x c := by
  have d := (shape m i).toShape
  constructor
  · rintro ⟨v,t,f,u,g⟩
    rw [atTop_eq v] at t
    rw [atPar_eq v] at f
    have w := (show anc (expr m i) 0 x c from .direct f).lt.trans v
    rw [atTop_eq w] at u
    rw [atPar_eq w] at g
    obtain ⟨z,q⟩ := (d.tip c v).resolve_left (by omega)
    have z₀ : x ≠ z := fun b => (by decide : (2:ℕ) ≠ 1)
      (u.symm.trans (b.symm ▸ q.1))
    have k : Second (expr m i) z x c := ⟨q,f⟩
    have b := k.of_front z₀
    obtain rfl := Option.some.inj (g.symm.trans b.2)
    exact ⟨v,b,k⟩
  rintro ⟨v,p,q⟩
  have w := q.right.trans v
  rw [siblings,atTop_eq v,atTop_eq w,atPar_eq v,atPar_eq w]
  exact ⟨v,q.1.profile.2.1,q.2,p.1.profile.2.1,p.2⟩

variable {α : Type} [Primcodable α]
theorem siblings_pr {p a x c : α → ℕ} (m)
    (u : Primrec p) (v : Primrec a) (b : Primrec x) (d : Primrec c) :
    PrimrecPred fun z => siblings m (p z) (a z) (x z) (c z) :=
  (Primrec.nat_lt.comp d ((width_pr m).comp u)).and
    ((Primrec.eq.comp ((atTop_pr m).comp u d) (Primrec.const 2)).and
      ((Primrec.eq.comp (atPar_pr m u (Primrec.const 0) d) (Primrec.option_some.comp b)).and
        ((Primrec.eq.comp ((atTop_pr m).comp u b) (Primrec.const 2)).and
          (Primrec.eq.comp (atPar_pr m u (Primrec.const 0) b) (Primrec.option_some.comp v)))))

#print axioms siblings_iff
#print axioms siblings_pr
end Script

end OneY.WeakTR
