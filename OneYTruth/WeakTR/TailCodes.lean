import OneYTruth.WeakTR.TailTests

/-! A finite signature test on genuine history codes. Heights bound the universal row quantifier. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed

noncomputable def twins (m i j a b : ℕ) :=
  a ≤ width m i ∧ width m j = width m i+b ∧ ∀ y < width m i,
    (y < a ∨ atHeight m j (y+b) = atHeight m i y ∧ atTop m j (y+b) = atTop m i y ∧
      ∀ r < atHeight m i y, localRef (a+b) (atPar m j r (y+b)) = localRef a (atPar m i r y))

theorem no_above {s : ZeroY.Expr} {x r : ℕ} (t : ht s x ≤ r) :
    par s r x = none := by
  cases e : par s r x with
  | none => rfl
  | some y => exact (t.not_gt (floor_le (show anc s r y x from .direct e)).2).elim

theorem twins_iff {a b : ℕ} : twins m i j a b ↔ SameTail (expr m i) (expr m j) a b := by
  constructor
  · rintro ⟨l,v,e⟩
    refine ⟨l,v,?_⟩
    intro y k w
    change y < width m i at w
    have z : y+b < width m j := by omega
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
  have z : y+b < width m j := (Nat.add_lt_add_right w b).trans_eq h.size.symm
  rw [atHeight_eq z,atHeight_eq w,atTop_eq z,atTop_eq w]
  refine .inr ⟨h.height l w,h.tip l w,?_⟩
  intro r _
  rw [atPar_eq z,atPar_eq w]
  exact congrArg (fun t => t.2.2 r) (h.sign _ l w)

variable {α : Type} [Primcodable α]
theorem twins_pr {i j a b : α → ℕ} (m : ℕ) (u : Primrec i) (v : Primrec j)
    (d : Primrec a) (e : Primrec b) :
    PrimrecPred fun t => twins m (i t) (j t) (a t) (b t) := by
  have w := (width_pr m).comp u
  have f := @Primrec.fst α ℕ _ _
  have z := @Primrec.snd α ℕ _ _
  have l := Primrec.nat_add.comp z (e.comp f)
  have h := (atHeight_pr m).comp (u.comp f) z
  refine (Primrec.nat_le.comp d w).and ((Primrec.eq.comp ((width_pr m).comp v)
    (Primrec.nat_add.comp w e)).and (all_lt_pr w ?_))
  refine (Primrec.nat_lt.comp z (d.comp f)).or
    ((Primrec.eq.comp ((atHeight_pr m).comp (v.comp f) l) h).and
      ((Primrec.eq.comp ((atTop_pr m).comp (v.comp f) l)
        ((atTop_pr m).comp (u.comp f) z)).and (all_lt_pr h ?_)))
  have r := @Primrec.fst (α × ℕ) ℕ _ _
  exact Primrec.eq.comp
    (clip_pr ((Primrec.nat_add.comp d e).comp (f.comp r))
      (atPar_pr m (v.comp (f.comp r)) Primrec.snd (l.comp r)))
    (clip_pr (d.comp (f.comp r)) (atPar_pr m (u.comp (f.comp r)) Primrec.snd (z.comp r)))

#print axioms twins_iff
#print axioms twins_pr

end Script

end OneY.WeakTR
