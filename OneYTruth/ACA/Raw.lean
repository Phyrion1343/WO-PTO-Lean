import OneYTruth.ACA.Enumeration
import OneYTruth.PairPTO.PrimitiveIndex

/-! Relational program equations over an arbitrary number sort. -/
namespace OneY.PairPTO.ACA
open Nat.Partrec (Code)
open Calibration

structure Kit (N : Type) where
  zero : N
  S : N → N
  pair : N → N → N
  left : N → N
  right : N → N
  lookup : N → N
  run : Code → N → N → Prop

namespace Raw
def lookupCode : Code :=
  .comp .left (.prec .id (.comp .right (.comp .right .right)))

/-- Return one iff the input has two equal components. -/
def equalCode : Code :=
  .comp (.prec (.const 1) .zero)
    (.pair .zero (.comp (.prec .id (.const 1))
      (.pair NatOrder.program (.comp NatOrder.program (.pair .right .left)))))

def runCode (c : Code) : Code := .comp equalCode (.pair (.comp c .left) .right)
def runIndex (c : Code) : Nat := indexOf (runCode c)
def zeroIndex := runIndex .zero
def succIndex := runIndex .succ
def fstIndex := runIndex .left
def sndIndex := runIndex .right
def lookupIndex := runIndex lookupCode

end Raw
open Raw

structure Raw {N : Type} (W : Nat → N → N → Prop) extends Kit N where
  left_pair : ∀ a b, left (pair a b) = a
  right_pair : ∀ a b, right (pair a b) = b
  pair_unpair : ∀ a, pair (left a) (right a) = a
  left_le : ∀ a b, ¬ W lessIndex (pair a b) a
  right_le : ∀ a b, ¬ W lessIndex (pair a b) b
  append : ∀ c n x, ∃ d, lookup (pair d n) = x ∧
    ∀ i, W lessIndex i n → lookup (pair d i) = lookup (pair c i)
  functional : ∀ c x y z, run c x y → run c x z → y = z
  total : ∀ c, NoSearch c → ∀ x, ∃ y, run c x y
  test : ∀ c x y, W (indexOf c) x y ↔ run c (pair x y) (S zero)
  graph : ∀ c x y, W (runIndex c) x y ↔ run c x y
  zero_graph : ∀ x y, W zeroIndex x y ↔ y = zero
  succ_graph : ∀ x y, W succIndex x y ↔ y = S x
  fst_graph : ∀ x y, W fstIndex x y ↔ y = left x
  snd_graph : ∀ x y, W sndIndex x y ↔ y = right x
  lookup_graph : ∀ x y, W lookupIndex x y ↔ y = lookup x
  zero_eq : ∀ x y, run .zero x y ↔ y = zero
  succ_eq : ∀ x y, run .succ x y ↔ y = S x
  left_eq : ∀ x y, run .left x y ↔ y = left x
  right_eq : ∀ x y, run .right x y ↔ y = right x
  pair_eq : ∀ c d x y, run (.pair c d) x y ↔ ∃ u v, run c x u ∧ run d x v ∧ y = pair u v
  comp_eq : ∀ c d x y, run (.comp c d) x y ↔ ∃ u, run d x u ∧ run c u y
  prec_zero : ∀ c d a y, run (.prec c d) (pair a zero) y ↔ run c a y
  prec_succ : ∀ c d a i y, run (.prec c d) (pair a (S i)) y ↔
    ∃ u, run (.prec c d) (pair a i) u ∧ run d (pair a (pair i u)) y
  rfind_eq : ∀ c a m y, run (.rfind' c) (pair a m) y ↔
    ¬ W lessIndex y m ∧ run c (pair a y) zero ∧
      ∀ t, ¬ W lessIndex t m → W lessIndex t y → ∃ v, run c (pair a t) v ∧ v ≠ zero

namespace Raw

theorem runIndex_pr : Primrec runIndex :=
  indexOf_pr.comp (Code.primrec₂_comp.comp (Primrec.const equalCode)
    (Code.primrec₂_pair.comp (Code.primrec₂_comp.comp Primrec.id (Primrec.const Code.left))
      (Primrec.const Code.right)))

theorem lookupCode_pr : NoSearch lookupCode := by
  unfold lookupCode Code.id
  simp only [NoSearch,true_and]

private theorem mem_pair (c d : Code) (x y : Nat) :
    y ∈ (Code.pair c d).eval x ↔ ∃ u v, u ∈ c.eval x ∧ v ∈ d.eval x ∧ y = Nat.pair u v := by
  change y ∈ (Part.map Nat.pair (c.eval x)).bind (fun f => Part.map f (d.eval x)) ↔ _
  simp only [Part.mem_bind_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨f,⟨u,h,rfl⟩,v,k,rfl⟩
    exact ⟨u,v,h,k,rfl⟩
  · rintro ⟨u,v,h,k,rfl⟩
    exact ⟨_,⟨u,h,rfl⟩,v,k,rfl⟩

private theorem mem_comp (c d : Code) (x y : Nat) :
    y ∈ (Code.comp c d).eval x ↔ ∃ u, u ∈ d.eval x ∧ y ∈ c.eval u :=
  Part.mem_bind_iff

private theorem mem_prec_succ (c d : Code) (a i y : Nat) :
    y ∈ (Code.prec c d).eval (Nat.pair a (Nat.succ i)) ↔
      ∃ u, u ∈ (Code.prec c d).eval (Nat.pair a i) ∧ y ∈ d.eval (Nat.pair a (Nat.pair i u)) := by
  rw [Code.eval_prec_succ,Part.bind_eq_bind,Part.mem_bind_iff]

private theorem mem_rfind (c : Code) (a m y : Nat) :
    y ∈ (Code.rfind' c).eval (Nat.pair a m) ↔
      ¬ y < m ∧ 0 ∈ c.eval (Nat.pair a y) ∧
        ∀ t, ¬ t < m → t < y → ∃ v, v ∈ c.eval (Nat.pair a t) ∧ v ≠ 0 := by
  rw [Code.eval,Nat.unpaired,Nat.unpair_pair]
  let f : Nat → Part Bool := fun i => Part.map (fun v => decide (v = 0))
    (c.eval (Nat.pair a (i+m)))
  change y ∈ Part.map (fun i => i + m) (Nat.rfind f) ↔ _
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨v,prev⟩ := Nat.mem_rfind.mp hj
    obtain ⟨a',hv,va⟩ := (Part.mem_map_iff _).mp v
    have va' : a' = 0 := of_decide_eq_true va
    subst a'
    refine ⟨by omega,hv,fun t tm tj => ?_⟩
    obtain ⟨u,h,eq⟩ := (Part.mem_map_iff _).mp (prev (m := t-m) (by omega))
    rw [Nat.sub_add_cancel (by omega : m ≤ t)] at h
    exact ⟨u,h,of_decide_eq_false eq⟩
  · rintro ⟨ym,g,prev⟩
    refine ⟨y-m,Nat.mem_rfind.mpr ⟨?_,?_⟩,by omega⟩
    · refine (Part.mem_map_iff _).mpr ⟨0,?_,rfl⟩
      rwa [Nat.sub_add_cancel (by omega : m ≤ y)]
    · intro i hi
      obtain ⟨v,h,k⟩ := prev (i+m) (by omega) (by omega)
      exact (Part.mem_map_iff _).mpr ⟨v,h,decide_eq_false k⟩

theorem noSearch_total : ∀ c : Code, NoSearch c → ∀ x, ∃ y, y ∈ c.eval x := by
  intro c
  induction c with
  | zero => exact fun _ _ => ⟨0,Part.mem_some _⟩
  | succ => exact fun _ x => ⟨x+1, Part.mem_some _⟩
  | left => exact fun _ x => ⟨x.unpair.1,Part.mem_some _⟩
  | right => exact fun _ x => ⟨x.unpair.2,Part.mem_some _⟩
  | pair c d hc hd =>
    intro h x
    obtain ⟨u,w⟩ := hc h.1 x
    obtain ⟨v,k⟩ := hd h.2 x
    exact ⟨_,(mem_pair _ _ _ _).mpr ⟨u,v,w,k,rfl⟩⟩
  | comp c d hc hd =>
    intro h x
    obtain ⟨u,w⟩ := hd h.2 x
    obtain ⟨v,k⟩ := hc h.1 u
    exact ⟨_,(mem_comp _ _ _ _).mpr ⟨u,w,k⟩⟩
  | prec c d hc hd =>
    intro h x
    obtain ⟨a,b,rfl⟩ : ∃ a b, Nat.pair a b = x := ⟨_,_,Nat.pair_unpair x⟩
    induction b with
    | zero => rw [Code.eval_prec_zero]; exact hc h.1 a
    | succ b ih =>
      obtain ⟨u,w⟩ := ih
      obtain ⟨v,k⟩ := hd h.2 (Nat.pair a (Nat.pair b u))
      exact ⟨_,(mem_prec_succ _ _ _ _ _).mpr ⟨u,w,k⟩⟩
  | rfind' _ _ => exact fun h => False.elim h

end Raw
namespace Raw
private theorem do_comp {c d : Code} {x u : Nat} (v : d.eval x = Part.some u) :
    (Code.comp c d).eval x = c.eval u := by
  change (d.eval x).bind (fun i => c.eval i) = _
  rw [v,Part.bind_some]

private theorem do_pair {c d : Code} {x u v : Nat} (a : c.eval x = Part.some u)
    (b : d.eval x = Part.some v) : (Code.pair c d).eval x = Part.some (Nat.pair u v) :=
  Part.eq_some_iff.mpr ((mem_pair _ _ _ _).mpr
    ⟨u,v,Part.eq_some_iff.mp a,Part.eq_some_iff.mp b,rfl⟩)

private theorem do_left (x y : Nat) : Code.left.eval (Nat.pair x y) = Part.some x := by
  change Part.some (Nat.pair x y).unpair.1 = _
  rw [Nat.unpair_pair]

private theorem do_right (x y : Nat) : Code.right.eval (Nat.pair x y) = Part.some y := by
  change Part.some (Nat.pair x y).unpair.2 = _
  rw [Nat.unpair_pair]

private theorem do_or (a b : Nat) :
    (Code.prec .id (.const 1)).eval (Nat.pair a b) = Part.some (if b = 0 then a else 1) := by
  induction b with
  | zero => rw [Code.eval_prec_zero,Code.eval_id,if_pos rfl]
  | succ i ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,Code.eval_const,if_neg (Nat.succ_ne_zero i)]

private theorem do_not (b : Nat) :
    (Code.prec (.const 1) .zero).eval (Nat.pair 0 b) = Part.some (if b = 0 then 1 else 0) := by
  induction b with
  | zero => rw [Code.eval_prec_zero,Code.eval_const,if_pos rfl]
  | succ i ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some,if_neg (Nat.succ_ne_zero i)]
    rfl

theorem equal_eval (a b : Nat) :
    equalCode.eval (Nat.pair a b) = Part.some (if a = b then 1 else 0) := by
  have flip := do_pair (do_right a b) (do_left a b)
  have test := do_pair (NatOrder.computes a b)
    ((do_comp (c := NatOrder.program) flip).trans (NatOrder.computes b a))
  have z : Code.zero.eval (Nat.pair a b) = Part.some 0 := rfl
  have cmp := (do_comp (c := .prec .id (.const 1)) test).trans (do_or _ _)
  rw [equalCode,do_comp (do_pair z cmp),do_not]
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp
  · simp [h,h.ne']

theorem standard_test_code (c : Code) (x y : Nat) :
    standard (indexOf c) x y ↔ 1 ∈ c.eval (Nat.pair x y) := by
  rw [standard_index]
  exact Code.evaln_complete.symm

theorem standard_run (c : Code) (x y : Nat) :
    standard (runIndex c) x y ↔ y ∈ c.eval x := by
  rw [runIndex,standard_test_code,runCode,mem_comp]
  constructor
  · rintro ⟨i,h,v⟩
    obtain ⟨a,b,t,s,rfl⟩ := (mem_pair _ _ _ _).mp h
    rw [do_right,Part.mem_some_iff] at s
    rw [do_comp (do_left x y)] at t
    rw [equal_eval,Part.mem_some_iff] at v
    split at v
    · convert t using 1
      omega
    · omega
  · intro h
    refine ⟨Nat.pair y y,(mem_pair _ _ _ _).mpr ⟨y,y,?_,?_,rfl⟩,?_⟩
    · rwa [do_comp (do_left x y)]
    · exact Part.eq_some_iff.mp (do_right _ _)
    · rw [equal_eval,if_pos rfl]
      exact Part.mem_some _
end Raw

namespace Raw

private def tails (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => (tails x i).unpair.2

private theorem eval_tails (x i : Nat) :
    (Code.prec .id (.comp .right (.comp .right .right))).eval (Nat.pair x i)
      = Part.some (tails x i) := by
  induction i with
  | zero => rw [Code.eval_prec_zero, Code.eval_id]; rfl
  | succ i ih =>
    rw [Code.eval_prec_succ,ih,Part.bind_eq_bind,Part.bind_some]
    have p := (do_comp (c := .right) (do_right x (Nat.pair i (tails x i)))).trans (do_right _ _)
    rw [do_comp p]
    rfl

private def read (z : Nat) : Nat := (tails z.unpair.1 z.unpair.2).unpair.1

private theorem eval_lookup (z : Nat) : lookupCode.eval z = Part.some (read z) := by
  obtain ⟨x,i,rfl⟩ : ∃ x i, Nat.pair x i = z := ⟨_,_,Nat.pair_unpair z⟩
  rw [read,Nat.unpair_pair,lookupCode,do_comp (eval_tails _ _)]
  rfl

private theorem tails_succ (x z i : Nat) : tails (Nat.pair x z) (i+1) = tails z i := by
  induction i with
  | zero => simp [tails]
  | succ i ih => exact congrArg (fun a => Nat.unpair a |>.2) ih

private theorem append_read (c n x : Nat) :
    ∃ d, read (Nat.pair d n) = x ∧ ∀ i, i < n → read (Nat.pair d i) = read (Nat.pair c i) := by
  induction n generalizing c with
  | zero => exact ⟨Nat.pair x 0,by simp [read,tails],fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ : ∃ a b, Nat.pair a b = c := ⟨_,_,Nat.pair_unpair c⟩
    obtain ⟨d,h,k⟩ := ih b
    refine ⟨Nat.pair a d,?_,fun i hi => ?_⟩
    · simpa only [read,Nat.unpair_pair,tails_succ] using h
    · cases i with
      | zero => simp [read,tails]
      | succ i => simpa only [read,Nat.unpair_pair,tails_succ] using k i (by omega)

def standardModel : Raw standard where
  zero := 0
  S := Nat.succ
  pair := Nat.pair
  left x := x.unpair.1
  right x := x.unpair.2
  lookup := read
  run c x y := y ∈ c.eval x
  left_pair := by simp
  right_pair := by simp
  pair_unpair := Nat.pair_unpair
  left_le := by rw [standard_less]; exact fun x y => Nat.not_lt.mpr (Nat.left_le_pair x y)
  right_le := by rw [standard_less]; exact fun x y => Nat.not_lt.mpr (Nat.right_le_pair x y)
  append := by rw [standard_less]; exact append_read
  functional _ _ _ _ := Part.mem_unique
  total := noSearch_total
  test := standard_test_code
  graph := standard_run
  zero_graph x y := (standard_run .zero x y).trans Part.mem_some_iff
  succ_graph x y := (standard_run .succ x y).trans Part.mem_some_iff
  fst_graph x y := (standard_run .left x y).trans Part.mem_some_iff
  snd_graph x y := (standard_run .right x y).trans Part.mem_some_iff
  lookup_graph x y := by rw [lookupIndex,standard_run,eval_lookup,Part.mem_some_iff]
  zero_eq _ _ := Part.mem_some_iff
  succ_eq _ _ := Part.mem_some_iff
  left_eq _ _ := Part.mem_some_iff
  right_eq _ _ := Part.mem_some_iff
  pair_eq := mem_pair
  comp_eq := mem_comp
  prec_zero c d a y := by rw [Code.eval_prec_zero]
  prec_succ := mem_prec_succ
  rfind_eq := by rw [standard_less]; exact mem_rfind

end Raw
#print axioms Raw.standardModel

end OneY.PairPTO.ACA
