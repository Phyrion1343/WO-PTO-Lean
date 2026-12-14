import OneYTruth.Gap.NameScheduled

namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {k : ℕ} {B : Base} {i j : Ix k B}
    {s t u v : Sym k B} {n m d : Number B} {a b f g : Obj B}

variable {R : History k B}

theorem atoms {E F : Sym k B → Sym k B → Prop} (l : ListOf B.H i n g)
    (e : ∀ s t : Sym k B, s.1 < i → t.1 < i → (E s t ↔ F s t)) :
    Atom B.H g a E ↔ Atom B.H g a F := by
  refine exists_congr fun u => exists_congr fun v => and_congr Iff.rfl ?_
  refine exists_congr fun s => exists_congr fun t => and_congr_right fun p =>
    and_congr_right fun q => ?_
  exact e s t (l.before p) (l.before q)

theorem reads_before (i : Ix k B) (d : Number B) (r : Number B)
    (l : s.1 < i) (m : t.1 < i) :
    letI := numOrder B.H
    same (prev R (time i r d)) s t ↔ same R s t := by
  letI := numOrder B.H
  exact and_iff_right (Prod.Lex.lt_iff.mpr (.inl (max_lt l m)))

namespace Solves
variable (h : Solves R)
include h

theorem mem_before (i : Ix k B) (d : Number B) (l : s.1 < i) (m : t.1 < i) :
    letI := numOrder B.H
    member (prev R (time i (zNum B.H) d)) s t ↔ member R s t := by
  letI := numOrder B.H
  apply exists_congr
  intro u
  have e : child (prev R (time i (zNum B.H) d)) u t ↔ child R u t :=
    and_iff_right (Prod.Lex.lt_iff.mpr (.inl m))
  rw [e]
  exact and_congr_right fun b => reads_before _ _ _ l ((h.old b).trans m)

theorem computes (i : Ix k B) : Computes B.H i (same R) (member R) (value R i) := by
  letI := numOrder B.H
  intro n d f g
  let J := prev R (time i (zNum B.H) d)
  have e : value J i = (fun m j p q => cast B.H j < cast B.H d ∧ value R i m j p q) := by
    funext m j p q
    apply propext
    refine and_congr ?_ Iff.rfl
    change time i (zNum B.H) j < time i (zNum B.H) d ↔ _
    simp only [time,Prod.Lex.lt_iff,ofLex_toLex,lt_self_iff_false,false_or,
      and_iff_right,eq_self]
    rfl
  refine (h.truth i n d f g).trans ?_
  change EvalBody _ _ _ _ _ _ _ _ (value J i) ↔ _
  rw [e]
  unfold EvalBody
  apply and_congr Iff.rfl
  apply and_congr_right
  intro l
  apply exists_congr
  intro p
  refine or_congr (and_congr Iff.rfl ?_) (or_congr (and_congr Iff.rfl ?_) Iff.rfl)
  · exact atoms l (fun s t a b => reads_before i d _ a b)
  exact atoms l (fun s t a b => h.mem_before i d a b)

end Solves
#print axioms Solves.computes
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
