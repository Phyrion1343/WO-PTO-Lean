import OneYTruth.Gap.RunEquations

/-! Functionality of every program and totality of search-free programs.
Both induction predicates are formulas in the pure head language. -/
namespace OmegaY.PTO.Gap.Thin.BareRun
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Nat.Partrec (Code)
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

open BareNumbers (Naturals Arithmetic)
open BarePair (Pairing)
open OldInduction (old)
open NatPlus (wObj)
open Calibration (NoSearch)
variable {H : HeadData V} {N : Naturals H} {B : Arithmetic H N} (P : Pairing H N B)
local notation "ι" => OldInduction.old H
local notation "ω₀" => wObj H


def uniqueForm (c : Code) :=
  Formula.neg (bounded 1 3 (bounded 2 3 (.and (call (program c) 3 4 0 1)
    (.and (call (program c) 3 4 0 2) (.neg (.eq 1 2))))))

theorem unique_matrix (c : Code) : Matrix false (uniqueForm c) :=
  .neg (.bd _ _ (by decide) (.bd _ _ (by decide) (.both (call_small _ _ _ _ _)
    (.both (call_small _ _ _ _ _) (.neg (.eq _ _))))))

theorem unique_real (c : Code) (a i : Num V) :
    (uniqueForm c).Real (part V) (fun _ => True)
      (update (HeadRec.prepare H a) 0 (ι i)) (fun _ _ => False) ↔
      ∀ y z, run H c (P.pair a i) y → run H c (P.pair a i) z → y = z := by
  simp (disch := decide) only [uniqueForm,HeadRec.prepare,bounded,Real,bel,call_read,
    update_of_ne,update_self]
  simp only [← show ∀ x y : Old V, Mem (part V) x y ↔ part V 0 x y from fun _ _ => Iff.rfl,
    exists_num,call_iff P,(OldInduction.old_inj H).eq_iff]
  simp only [not_exists,not_and,not_not]

theorem unique_rec (c d : Code)
    (init : ∀ x y z, run H c x y → run H c x z → y = z)
    (next : ∀ x y z, run H d x y → run H d x z → y = z)
    (a : Num V) : ∀ i y z, run H (.prec c d) (P.pair a i) y →
        run H (.prec c d) (P.pair a i) z → y = z := by
  apply BareNumbers.induction H N _ (unique_matrix (.prec c d)) (HeadRec.prepare H a) _
    (unique_real P _ a)
  · intro y z l r
    exact init a y z ((prec_zero P _ _ _ _).mp l) ((prec_zero P _ _ _ _).mp r)
  · intro i ih y z l r
    obtain ⟨u,h,t⟩ := (prec_succ P _ _ _ _ _).mp l
    obtain ⟨v,k,s⟩ := (prec_succ P _ _ _ _ _).mp r
    obtain rfl := ih _ _ h k
    exact next _ _ _ t s

theorem unique_search (c : Code) (ih : ∀ x y z, run H c x y → run H c x z → y = z)
    (a m y z : Num V) (l : run H (.rfind' c) (P.pair a m) y)
    (r : run H (.rfind' c) (P.pair a m) z) : y = z := by
  letI := numOrder H
  obtain ⟨yl,cy,hy⟩ := (rfind_eq P _ _ _ _).mp l
  obtain ⟨zl,cz,hz⟩ := (rfind_eq P _ _ _ _).mp r
  rcases lt_trichotomy y z with h|h|h
  · obtain ⟨v,hv,ne⟩ := hz y yl ((num_lt H _ _).mp h)
    exact (ne (ih _ _ _ hv cy)).elim
  · exact h
  · obtain ⟨v,hv,ne⟩ := hy z zl ((num_lt H _ _).mp h)
    exact (ne (ih _ _ _ hv cz)).elim

include P in
theorem functional (c : Code) : ∀ x y z, run H c x y → run H c x z → y = z := by
  induction c with
  | zero => simp only [zero_eq N]; grind
  | succ => simp only [succ_eq N]; grind
  | left => simp only [left_eq P]; grind
  | right => simp only [right_eq P]; grind
  | comp c d ih jh =>
    intro x y z l r
    obtain ⟨u,e,g⟩ := (comp_eq _ _ _ _).mp l
    obtain ⟨v,f,k⟩ := (comp_eq _ _ _ _).mp r
    obtain rfl := jh x u v e f
    exact ih u y z g k
  | pair c d ih jh =>
    intro x y z l r
    obtain ⟨u,v,e,g,rfl⟩ := (pair_eq P _ _ _ _).mp l
    obtain ⟨u',v',f,k,rfl⟩ := (pair_eq P _ _ _ _).mp r
    exact congrArg₂ P.pair (ih x u u' e f) (jh x v v' g k)
  | prec c d ih jh =>
    intro x
    rw [← P.pair_unpair x]
    exact unique_rec P c d ih jh _ _
  | rfind' c ih =>
    intro x
    rw [← P.pair_unpair x]
    exact unique_search P c ih _ _

def totalForm (c : Code) := bounded 1 3 (call (program c) 3 4 0 1)

theorem total_matrix (c : Code) : Matrix false (totalForm c) :=
  .bd _ _ (by decide) (call_small _ _ _ _ _)

theorem total_real (c : Code) (a i : Num V) :
    (totalForm c).Real (part V) (fun _ => True)
      (update (HeadRec.prepare H a) 0 (ι i)) (fun _ _ => False) ↔
      ∃ y, run H c (P.pair a i) y := by
  simp (disch := decide) only [totalForm,HeadRec.prepare,bounded,Real,bel,call_read,
    update_of_ne,update_self]
  simp only [← show ∀ x y : Old V, Mem (part V) x y ↔ part V 0 x y from fun _ _ => Iff.rfl,
    exists_num,call_iff P]

include P in
theorem total (c : Code) : NoSearch c → ∀ x, ∃ y, run H c x y := by
  induction c with
  | zero => exact fun _ _ => ⟨_,(zero_eq N _ _).mpr rfl⟩
  | succ => exact fun _ _ => ⟨_,(succ_eq N _ _).mpr rfl⟩
  | left => exact fun _ _ => ⟨_,(left_eq P _ _).mpr rfl⟩
  | right => exact fun _ _ => ⟨_,(right_eq P _ _).mpr rfl⟩
  | pair c d ih jh =>
    intro h x
    obtain ⟨u,e⟩ := ih h.1 x
    obtain ⟨v,f⟩ := jh h.2 x
    exact ⟨_,(pair_eq P _ _ _ _).mpr ⟨u,v,e,f,rfl⟩⟩
  | comp c d ih jh =>
    intro h x
    obtain ⟨u,e⟩ := jh h.2 x
    obtain ⟨v,f⟩ := ih h.1 u
    exact ⟨v,(comp_eq _ _ _ _).mpr ⟨u,e,f⟩⟩
  | prec c d ih jh =>
    intro h x
    rw [← P.pair_unpair x]
    generalize P.left x = a
    generalize P.right x = i
    revert i
    apply BareNumbers.induction H N _ (total_matrix (.prec c d)) (HeadRec.prepare H a) _
      (total_real P _ a)
    · obtain ⟨v,f⟩ := ih h.1 a
      exact ⟨v,(prec_zero P _ _ _ _).mpr f⟩
    · rintro i ⟨u,e⟩
      obtain ⟨v,f⟩ := jh h.2 (P.pair a (P.pair i u))
      exact ⟨v,(prec_succ P _ _ _ _ _).mpr ⟨u,e,f⟩⟩
  | rfind' => intro h; exact False.elim h

#print axioms functional
#print axioms total

end OmegaY.PTO.Gap.Thin.BareRun
