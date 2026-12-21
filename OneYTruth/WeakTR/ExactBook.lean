import OneYTruth.WeakTR.Interpret

/-! Finite lists of lower-sort hypotheses characterize exactly the same recursive well-orders. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ} {Γ : Sheet}

variable {B : Diagram} {v : Names} {n : ℕ} {P : Presentation}

theorem build (m : Models B Flat.axioms) (n : ℕ) : ∃ v, Installed B v n := by
  induction n with
  | zero => exact ⟨Val.ident,fun _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    by_cases t : ∃ r : Request, r.legal ∧ name r = n
    · obtain ⟨r,d,rfl⟩ := t
      obtain ⟨y,a⟩ := deliver m h d
      let w := v.write r.sort (name r) y
      have k : Agrees v w (name r) := by
        intro s i l
        simp [w,ne_of_lt l]
      refine ⟨w,?_⟩
      intro z g l
      obtain b|b := lt_or_eq_of_le (Nat.le_of_lt_succ l)
      · rw [← k _ _ b]
        exact k.check b.le (h z g b)
      obtain rfl := distinct b
      rw [show w.value z.sort (name z) = y by simp [w]]
      exact k.check le_rfl a
    exact ⟨v,fun r d l => h _ d (lt_of_le_of_ne (Nat.le_of_lt_succ l)
      fun e => t ⟨r,d,e⟩)⟩

theorem write_twice (v : Names) (s : Kind) (x y z : ℕ) :
    (v.write s x y).write s x z = v.write s x z := by
  cases s <;> simp [Val.write]

theorem Installed.read (a : Installed B v n) (m : Models B Flat.axioms)
    (l : Older σ n) (h : Clause σ p) : B.holds (v.subst (Env.read σ)) p := by
  cases h with
  | basic _ t _ => exact m _ t _
  | @choose σ s x p g t =>
    have f := l s x
    rw [pick_eq] at f
    have k := a (.pick σ s x p) ⟨g,t⟩ f
    rw [seatPick,Env.read_put,Val.subst_write,Frame.holds]
    intro u
    rw [Frame.all_names]
    intro y
    rw [write_twice]
    exact (Frame.all_names _ _ _ _ _).mp (k u) _
  | @step σ i p d =>
    have f := l .ord 0
    rw [seat_eq] at f
    have k := a (.sectionAt σ p i) d f
    simp only [read_seat,Val.subst,comp_update]
    exact k

theorem bound (Γ : Sheet) : ∃ n, ∀ c ∈ Γ, Older c.env n := by
  refine ⟨(Γ.map (fun c => ceiling c.env)).sum+1,fun c m => (older _).mono ?_⟩
  exact Nat.succ_le_succ (List.single_le_sum (fun a _ => Nat.zero_le a) _ (List.mem_map_of_mem m))

theorem sound (H : Sheet) (a : Listed H) (d : Refute ∅ (target P ++ H)) :
    proves false P := by
  apply (Flat.flatten P).mpr
  apply OmegaY.PTO.Gap.Aux.complete
  intro B m t
  obtain ⟨n,l⟩ := bound H
  obtain ⟨v,k⟩ := build m n
  apply Refute.sound d B (fun _ h => h.elim) v
  intro c e
  rcases List.mem_append.mp e with j|j
  · obtain rfl := List.mem_singleton.mp j
    let φ : Form := F.numbers (inductionOn (ACA.indexOf P.index))
    let E := Flat.law m
    have same (w : Names) : B.holds w φ ↔
        ACA.Induct E.norm.sets (E.norm.test (ACA.indexOf P.index)) :=
      ((repackMap B).holds (proper_numbers _) w).symm.trans
        ((E.holds φ w).symm.trans (E.norm.challenge (Flat.normalize_flat m).eq (E.env w) P))
    exact neg.mpr (fun u => neg.mp (t _ List.mem_cons_self)
      ((same _).mpr ((same _).mp u)))
  obtain ⟨u,h⟩ := a c j
  rw [Claim.sat,u,pos]
  exact k.read m (l _ j) h

theorem exact_book (P : Presentation) : proves false P ↔
    ∃ H : Sheet, Listed H ∧ Refute ∅ (target P ++ H) :=
  ⟨fun h => inventory (grounded h),fun ⟨H,a,d⟩ => sound H a d⟩

theorem exact_proof (P : Presentation) : proves false P ↔ Proof (target P) :=
  ⟨grounded,fun h => (exact_book _).mpr (inventory h)⟩

#print axioms exact_book
#print axioms exact_proof

end Book

end OneY.WeakTR.Source
