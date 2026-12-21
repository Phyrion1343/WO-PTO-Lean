import OneYTruth.PairPTO.Primrec
import OneYTruth.WeakTR.History

/-! Primitive recursion for inherited chains and greatest eligible ancestors. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

abbrev Parents := List (Option ℕ)
def up (f : Parents) (i : ℕ) := f.getD i none

def follow (f : Parents) (z : ℕ × List ℕ) : ℕ × List ℕ :=
  (up f z.1).casesOn z fun p => (p,z.2 ++ [p])

def trace (f : Parents) (c : ℕ) := (follow f)^[c] (c,[])
def chain (f : Parents) (c : ℕ) := (trace f c).2
def root (f : Parents) (c : ℕ) := (trace f c).1

def Records (f : Parents) (F : ParentForest) (w : ℕ) :=
  ∀ c, c < w → up f c = F.parent c

variable {f : Parents} {F : ParentForest} {w c : ℕ}

theorem follow_none {z : ℕ × List ℕ} (q : up f z.1 = none) (n : ℕ) :
    (follow f)^[n] z = z :=
  Function.iterate_fixed (by simp [follow,q]) n

theorem trace_spec (d : Records f F w) (l : c < w) (n : ℕ) (cn : c ≤ n) (t : List ℕ) :
    (follow f)^[n] (c,t) = (F.root c,t ++ ancestorChain F.parent c n) := by
  induction n generalizing c t with
  | zero =>
    have h : F.parent c = none := by
      cases e : F.parent c with
      | none => rfl
      | some p => have := F.parent_left e; omega
    simp [ancestorChain,F.root_of_parent_none h]
  | succ n ih =>
    cases h : F.parent c with
    | none =>
      rw [follow_none (d c l |>.trans h)]
      simp [ancestorChain,h,F.root_of_parent_none h]
    | some p =>
      have e : follow f (c,t) = (p,t ++ [p]) := by simp [follow,d c l,h]
      have pc := F.parent_left h
      rw [Function.iterate_succ_apply,e,ih (by omega) (by omega)]
      simp [ancestorChain,h,F.root_of_parent_some h]

theorem chain_eq (d : Records f F w) (l : c < w) :
    chain f c = ancestorChain F.parent c c := by
  unfold chain trace
  rw [trace_spec d l c le_rfl]
  simp

theorem root_eq (d : Records f F w) (l : c < w) : root f c = F.root c := by
  unfold root trace
  rw [trace_spec d l c le_rfl]

theorem up_pr : Primrec₂ up := Primrec.list_getD none

theorem follow_pr : Primrec₂ follow := by
  apply Primrec₂.mk
  unfold follow
  apply Primrec.option_casesOn (up_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) Primrec.snd
  exact Primrec₂.mk (Primrec.snd.pair (Primrec.list_concat.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))

theorem trace_pr : Primrec₂ trace := by
  apply Primrec₂.mk
  exact Primrec.nat_iterate Primrec.snd (Primrec.snd.pair (Primrec.const []))
    (Primrec₂.mk (follow_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem chain_pr : Primrec₂ chain := Primrec.snd.comp₂ trace_pr
theorem root_pr : Primrec₂ root := Primrec.fst.comp₂ trace_pr

theorem greatest_pr {n : α → ℕ} {p : α → ℕ → Bool} (a : Primrec n) (b : Primrec₂ p) :
    Primrec fun x => greatestBelow? (n x) (p x) := by
  let g (x : α) (z : ℕ × Option ℕ) := bif p x z.1 then some z.1 else z.2
  have h : Primrec₂ g := by
    apply Primrec₂.mk
    have j := @Primrec.fst ℕ (Option ℕ) _ _
    exact Primrec.cond (b.comp Primrec.fst (j.comp Primrec.snd))
      (Primrec.option_some.comp (j.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.nat_rec' a (Primrec.const none) h).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih =>
    simp only [greatestBelow?,ih,g]
    cases p x i <;> rfl

theorem contains_pr {l : α → List ℕ} {c : α → ℕ} (a : Primrec l) (b : Primrec c) :
    Primrec fun t => (l t).contains (c t) := by
  have d := Primrec.nat_lt.comp (Primrec.list_idxOf.comp b a) (Primrec.list_length.comp a)
  apply d.decide.of_eq
  intro x
  simp [List.idxOf_lt_length_iff]

#print axioms trace_spec
#print axioms greatest_pr

end OneY.WeakTR.Chart
