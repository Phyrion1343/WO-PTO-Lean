import OneYTruth.ACA.RawCombinators

namespace OneY.PairPTO.ACA.Raw
open Calibration
open Nat.Partrec (Code)

abbrev Func := ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop},
  RawModel W → N → N

abbrev Pred := ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop},
  RawModel W → N → Prop

def PR (f : Func) : Prop :=
  ∃ c : Code, NoSearch c ∧ ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (x : N), R.run c x (f R x)

def PRPred (P : Pred) : Prop :=
  ∃ c : Code, NoSearch c ∧ ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (x : N), R.run c x R.one ↔ P R x

variable {f g : Func} {P Q : Pred}

theorem PR.id : PR (fun _ x => x) := by
  refine ⟨.id,⟨trivial,trivial⟩,?_⟩
  intro N l z W R x
  rw [← R.pair_unpair x]
  exact R.pair_eval (R.left_eval _ _) (R.right_eval _ _)

theorem PR.zero : PR (fun R _ => R.zero) :=
  ⟨.zero,trivial,fun R x => R.zero_eval x⟩

theorem PR.comp (a : PR f) (b : PR g) : PR (fun R x => f R (g R x)) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  exact ⟨.comp c d,⟨h,k⟩,fun R x => (R.comp_eval (t R x)).mpr (r R _)⟩

theorem PR.succ (a : PR f) : PR (fun R x => R.S (f R x)) :=
  (show PR (fun R x => R.S x) from
    ⟨.succ,trivial,fun R _ => (R.succ_eq _ _).mpr rfl⟩).comp a

theorem PR.left (a : PR f) : PR (fun R x => R.left (f R x)) :=
  (show PR (fun R x => R.left x) from
    ⟨.left,trivial,fun R _ => (R.left_eq _ _).mpr rfl⟩).comp a

theorem PR.right (a : PR f) : PR (fun R x => R.right (f R x)) :=
  (show PR (fun R x => R.right x) from
    ⟨.right,trivial,fun R _ => (R.right_eq _ _).mpr rfl⟩).comp a

theorem PR.lookup (a : PR f) : PR (fun R x => R.lookup (f R x)) :=
  (show PR (fun R x => R.lookup x) from
    ⟨lookupCode,lookupCode_pr,fun R x =>
      (R.graph _ _ _).mp ((R.lookup_graph x _).mpr rfl)⟩).comp a

theorem PR.pair (a : PR f) (b : PR g) : PR (fun R x => R.pair (f R x) (g R x)) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  exact ⟨.pair c d,⟨h,k⟩,fun R x => R.pair_eval (r R x) (t R x)⟩

theorem PR.eq (a : PR f) (b : PR g) : PRPred (fun R x => f R x = g R x) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  refine ⟨Raw.eq c d,eq_noSearch h k,?_⟩
  intro N l z W R x
  rw [R.eq_iff c d h k]
  simp only [R.run_iff (r R x),R.run_iff (t R x),exists_eq_left]

theorem PR.lt (a : PR f) (b : PR g) : PRPred (fun R x => f R x < g R x) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  refine ⟨Raw.lt c d,lt_noSearch h k,?_⟩
  intro N l z W R x
  rw [R.lt_iff c d h k]
  simp only [R.run_iff (r R x),R.run_iff (t R x)]
  exact ⟨fun ⟨_,_,e,v,m⟩ => e ▸ v ▸ m,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem PRPred.of_iff (a : PRPred P)
    (e : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x : N), P R x ↔ Q R x) : PRPred Q := by
  obtain ⟨c,h,r⟩ := a
  exact ⟨c,h,fun R x => (r R x).trans (e R x)⟩

theorem PRPred.pre (a : PRPred P) (b : PR f) : PRPred (fun R x => P R (f R x)) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  exact ⟨.comp c d,⟨h,k⟩,fun R x => (R.comp_eval (t R x)).trans (r R _)⟩

theorem PRPred.neg (a : PRPred P) : PRPred (fun R x => ¬P R x) := by
  obtain ⟨c,h,r⟩ := a
  exact ⟨Raw.neg c,neg_noSearch h,fun R x => (R.neg_iff c h x).trans (not_congr (r R x))⟩

theorem PRPred.and (a : PRPred P) (b : PRPred Q) :
    PRPred (fun R x => P R x ∧ Q R x) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := b
  exact ⟨con c d,con_noSearch h k,fun R x =>
    (R.con_iff c d h k x).trans (and_congr (r R x) (t R x))⟩

theorem PRPred.or (a : PRPred P) (b : PRPred Q) :
    PRPred (fun R x => P R x ∨ Q R x) :=
  (a.neg.and b.neg).neg.of_iff (fun _ _ => by simp [or_iff_not_imp_left])

theorem PRPred.imp (a : PRPred P) (b : PRPred Q) :
    PRPred (fun R x => P R x → Q R x) :=
  (a.and b.neg).neg.of_iff (fun _ _ => by simp)

theorem PRPred.iff (a : PRPred P) (b : PRPred Q) :
    PRPred (fun R x => P R x ↔ Q R x) :=
  ((a.imp b).and (b.imp a)).of_iff (fun _ _ => iff_iff_implies_and_implies.symm)

theorem PRPred.allBound (a : PRPred P) (b : PR f) :
    PRPred (fun R x => ∀ i, i < f R x → P R (R.pair x i)) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := PR.id.pair b
  refine ⟨.comp (Raw.allBound c) d,⟨allBound_noSearch h,k⟩,?_⟩
  intro N l z W R x
  rw [R.comp_eval (t R x),R.allBound_iff c h]
  exact forall_congr' fun _ => imp_congr_right fun _ => r R _

theorem PRPred.exBound (a : PRPred P) (b : PR f) :
    PRPred (fun R x => ∃ i, i < f R x ∧ P R (R.pair x i)) := by
  obtain ⟨c,h,r⟩ := a
  obtain ⟨d,k,t⟩ := PR.id.pair b
  refine ⟨.comp (Raw.exBound c) d,⟨exBound_noSearch h,k⟩,?_⟩
  intro N l z W R x
  rw [R.comp_eval (t R x),R.exBound_iff c h]
  exact exists_congr fun _ => and_congr_right fun _ => r R _

end OneY.PairPTO.ACA.Raw

