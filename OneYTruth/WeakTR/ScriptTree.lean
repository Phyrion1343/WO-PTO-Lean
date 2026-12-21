import OneYTruth.ACA.GeoBridge
import OneYTruth.WeakTR.Program

/-! A single-root KB tree on all numerical indices of one fixed term. Its laws involve only comparisons and finite words. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


noncomputable def path (m i : ℕ) := (History.read m i).val
noncomputable def digit (m i : ℕ) := (path m i).getD ((path m i).length-1) 0
def Sub (m p q : ℕ) := ∃ a, path m q = path m p ++ a
def Child (m p q : ℕ) := ∃ a, path m q = path m p ++ [a]

theorem dig (h : Child m p q) : path m q = path m p ++ [digit m q] := by
  obtain ⟨a,e⟩ := h
  simp [digit,e,List.getD_eq_getElem?_getD]

theorem cancel (p q r : List ℕ) :
    Before (p ++ q) (p ++ r) ↔ Before q r := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [Before,ih]

theorem inject (h : path m i = path m j) : i = j := by
  have k : History.read m i = History.read m j := Subtype.ext h
  simpa only [History.write_read] using congrArg (History.write m) k

theorem valid (m i) : History.tree.valid (term m).val (path m i) := (History.read _ _).property

theorem pick {v} (h : path m q = path m p ++ i :: v) :
    ∃ t, Child m p t ∧ Sub m t q := by
  let l := path m p ++ [i]
  have k : History.tree.valid (term m).val l := by
    apply History.tree.valid_prefix (q:=v)
    rw [show l ++ v = path m q by simp [l,h]]
    exact valid m q
  let a := History.write m ⟨l,k⟩
  have e : path m a = l := by simp [path,a,History.read_write]
  exact ⟨a,⟨i,e⟩,v,by simp [h,e,l]⟩

theorem split (h : Sub m p q) : q = p ∨ ∃ t, Child m p t ∧ Sub m t q := by
  obtain ⟨v,g⟩ := h
  cases v with
  | nil => rw [List.append_nil] at g; exact .inl (inject g)
  | cons i v => exact .inr (pick g)

theorem sibling (c : Child m p q) (s : Sub m p t) (b : History.lt m t q) :
    Sub m q t ∨ ∃ u, Child m p u ∧ digit m u < digit m q ∧ Sub m u t := by
  change Before (path m t) (path m q) at b
  obtain ⟨v,h⟩ := s
  rw [h,dig c,cancel] at b
  cases v with
  | nil => contradiction
  | cons i v =>
    rcases b with r|⟨r,_⟩
    · obtain ⟨u,w,a⟩ := pick h
      obtain ⟨z,e⟩ := a
      have k := e
      rw [h,dig w,List.append_assoc] at k
      have d : i = digit m u := (List.cons.inj (List.append_cancel_left k)).1
      exact .inr ⟨_,w,d.symm.trans_lt r,z,e⟩
    exact .inl ⟨v,by simp [dig c,h,r]⟩

noncomputable def scripts (m : ℕ) : Geo.Tree ℕ where
  root _ := 0
  sub := Sub m
  child := Child m
  digit := digit m
  lt := History.lt m
  irrefl := by letI := History.order m; exact Std.Irrefl.irrefl
  trans := by letI := History.order m; exact fun _ _ _ h k => _root_.trans h k
  cover i := ⟨0,path m i,rfl⟩
  roots := fun {_ y} _ => .inl ⟨path m y,rfl⟩
  split := split
  before := by
    intro p q h
    change Before (path m q) (path m p)
    rw [dig h]
    simpa using (cancel (path m p) [digit m q] []).mpr trivial
  siblings := sibling

#print axioms scripts
end Script

end OneY.WeakTR
