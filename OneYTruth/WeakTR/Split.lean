import OneYTruth.WeakTR.Batch

/-! A real ordinary cut used to retain both a frozen argument and a later image of the archive. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}

/-- The interval preserved once is [0,last s). The interval also
preserved in the last copy is [0,y]. No claim on the unused tail. -/
structure Split (s u : ZeroY.Expr) (c k y : ℕ) (f : ℕ → ℕ) : Prop where
  descent : StrictDescent u s
  old : Fixes s u (last s)
  new : Carry s u (y+1) f
  root : f c = last s
  pay : anc s k c (last s)
  left : c ≤ y
  right : y < last s
  terminal : last u = f y
  fixed : ∀ t, t < c → f t = t
  late : ∀ t, c ≤ t → f t = t+(last s-c)
  levels : ∀ t, t ≤ y → ht u (f t) = ht s t
  cross : ∀ t i, anc s i t (last s) → i < k → anc u i t (f c)
  leg : ∀ t i, t ≤ y → (t ≠ c ∨ k = 0) →
    par u i (f t) = (par s i t).map f

theorem split_at (d : anc s k c (last s)) (top₀ : top s c = 1 ∨ k = 0)
    (v : c ≤ y) (w : y < last s) :
    ∃ u f, Split s u c k y f := by
  obtain ⟨z,path,l,a,h,t⟩ := endpoint_at (lt_last d.lt) d
  let F := column h 1
  let r := expand z 1
  have f : StrictMono F := Cold.mono h _
  have root : F c = last s := (sew h).trans l
  have v₀ : last s ≤ F y := root.symm.trans_le (f.monotone v)
  have z₀ : Fixes s r (last s) := combine a (frozen z 1) le_rfl l.ge
  have hl := w.trans_eq l.symm
  have o := cropped r (F y)
  have u := Cold.fresh h (Nat.le_refl 1) hl
  have p : top z c = 1 ∨ k = 0 :=
    top₀.imp_left fun e => (a.topValue d.lt).symm.trans e
  have good (i) (u : i < y+1) : F i < F y+1 := Nat.lt_succ_of_le (f.monotone (Nat.le_of_lt_succ u))
  have rz := Cold.whole h p (Nat.le_refl 1)
  have rw₀ : Carry s r (last s) F := (show Carry z r (last s) F by rw [← l]; exact rz).pre a
  refine ⟨crop r (F y),F,strict_path path (old_nonempty (cut_left h)) (N:=1) (path_take _ _),
    combine z₀ o le_rfl (v₀.trans (Nat.le_succ _)),(rw₀.shorten w).after o good,root,d,v,w,
    by rw [last,crop_len u,Nat.add_sub_cancel],fun _ t => Cold.fixed h t,?_,?_,?_,?_⟩
  · intro i j
    unfold F
    rw [Cold.move h j,l,Nat.one_mul]
  · intro i j
    exact (o.height (good i (Nat.lt_succ_of_le j))).symm.trans
      ((Cold.profile h le_rfl (j.trans_lt hl)).1.trans (a.height (j.trans_lt w)).symm)
  · intro x i j b
    apply (keep_anc o (good c (Nat.lt_succ_of_le v))).mp
    have h₀ : anc z i x (last z) := by
      rw [l]
      exact (parent_ancestors le_rfl ((a.rows i).2) (t i b).symm x).mp j
    change anc r i x (column h (0+1) c)
    rw [Cold.next,← Cold.col_zero h x]
    exact (Cold.path h (Nat.zero_le 1) (.inr ⟨rfl,by decide,b⟩)).mpr h₀
  intro x i j g
  refine ((o.rows i).2 _ (good x (Nat.lt_succ_of_le j))).symm.trans ?_
  exact (Cold.leg h le_rfl (j.trans_lt hl) g i).trans
    (congrArg (Option.map F) ((a.rows i).2 _ (j.trans_lt w)).symm)

#print axioms split_at

end Seed

end OneY.WeakTR
