import OneYTruth.Gap.BareNumbers

/-!
# Pairing on the natural numbers of the head

Inside the shared number order, the interval from n² up to (n+1)² is
partitioned at n²+n. The first part codes (x,n) for x<n and the second
part codes (n,y) for y≤n. All uses of induction and minimization are
restricted to pure formulas of the head, even when the order is
externally ill-founded.
-/
namespace OmegaY.PTO.Gap.Thin.BarePair
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BareNumbers (Naturals Arithmetic)
open OldInduction (old)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N : Naturals H} {B : Arithmetic H N} {a b : Num V}
  {f g : Num V → Num V}

structure Pairing (H : HeadData V) (N : Naturals H) (B : Arithmetic H N) where
  pair : Num V → Num V → Num V
  left : Num V → Num V
  right : Num V → Num V
  left_pair : ∀ x y, left (pair x y) = x
  right_pair : ∀ x y, right (pair x y) = y
  pair_unpair : ∀ i, pair (left i) (right i) = i
  left_le : ∀ x y, ¬Mem V (pair x y).val x.val
  right_le : ∀ x y, ¬Mem V (pair x y).val y.val
  law : ∀ x y, (Mem V x.val y.val → B.plus (B.times y y) x = pair x y) ∧
    (¬Mem V x.val y.val → B.plus (B.plus (B.times x x) x) y = pair x y)

def sat (p : Formula) (σ : ℕ → Old V) :=
  p.Real (part V) (fun _ => True) σ (fun _ _ => False)

structure Ready (H : HeadData V) (a b x : Num V) (σ : ℕ → Old V) : Prop where
  arg : (σ 0).val = x.val
  w : (σ 1).val = H.omega
  l : (σ 2).val = a.val
  r : (σ 3).val = b.val

theorem Ready.updateAt {σ : ℕ → Old V} {x : Num V} (s : Ready H a b x σ)
    (i : ℕ) (u : Num V) (e : 4 ≤ i) : Ready H a b x (update σ i (OldInduction.old H u)) := by
  constructor <;> simp (disch := omega) only [update_of_ne,s.arg,s.w,s.l,s.r]

/-- An expression with argument slot 0 and two fixed parameters. The
output slot can be any index at or above 4. -/
def Term (H : HeadData V) (a b : Num V) (f : Num V → Num V) : Prop :=
  ∀ j, 4 ≤ j → ∃ p, Matrix false p ∧ ∀ σ (x y : Num V), Ready H a b x σ → (σ j).val = y.val →
    (sat p σ ↔ f x = y)

theorem arg (H : HeadData V) (a b : Num V) : Term H a b (fun i => i) := by
  intro j _
  refine ⟨.eq 0 j,.eq _ _,fun σ x y s e => ?_⟩
  change σ 0 = σ j ↔ x = y
  rw [← Subtype.val_inj,s.arg,e,Subtype.val_inj]

theorem fst (H : HeadData V) (a b : Num V) : Term H a b (fun _ => a) := by
  intro j _
  refine ⟨.eq 2 j,.eq _ _,fun σ x y s e => ?_⟩
  change σ 2 = σ j ↔ a = y
  rw [← Subtype.val_inj,s.l,e,Subtype.val_inj]

theorem snd (H : HeadData V) (a b : Num V) : Term H a b (fun _ => b) := by
  intro j _
  refine ⟨.eq 3 j,.eq _ _,fun σ x y s e => ?_⟩
  change σ 3 = σ j ↔ b = y
  rw [← Subtype.val_inj,s.r,e,Subtype.val_inj]

theorem Term.succ (d : Term H a b f) (N : Naturals H) :
    Term H a b (fun i => N.S (f i)) := by
  intro j l
  obtain ⟨p,m,spec⟩ := d (j+1) (by omega)
  refine ⟨bounded (j+1) 1 (.and p (Check.succOf (j+1) j)),
    .bd _ _ (by omega) (.both m (Pure.succ_matrix _ _)),fun σ x y h e => ?_⟩
  unfold sat
  rw [PairGraph.bounded_num H _ _ _ (by omega) _ h.w]
  have sv (z : Num V) : (update σ (j+1) (OldInduction.old H z) (j+1)).val = z.val := by
    simp [OldInduction.old]
  have correct (z : Num V) := spec _ x z (h.updateAt (j+1) z (by omega)) (sv z)
  unfold sat at correct
  simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
    correct,exists_eq_left']
  rw [Check.succ_real]
  rw [update_self,update_of_ne (show j ≠ j+1 by omega),show σ j = OldInduction.old H y from Subtype.ext e]
  exact (N.succ_spec _ _).trans eq_comm

theorem Term.binary {o : Num V → Num V → Num V} (P : PairGraph.Defines H o)
    (d : Term H a b f) (e : Term H a b g) : Term H a b (fun i => o (f i) (g i)) := by
  intro j l
  obtain ⟨p,m,spec⟩ := d (j+1) (by omega)
  obtain ⟨q,n,read⟩ := e (j+2) (by omega)
  refine ⟨bounded (j+1) 1 (.and p (bounded (j+2) 1 (.and q (P.form 1 (j+1) (j+2) j)))),
    .bd _ _ (by omega) (.both m (.bd _ _ (by omega) (.both n (P.small _ _ _ _)))),
    fun σ x y h eq => ?_⟩
  unfold sat
  rw [PairGraph.bounded_num H _ _ _ (by omega) _ h.w]
  have correct (z : Num V) := spec _ x z (h.updateAt (j+1) z (by omega)) (by simp [OldInduction.old])
  unfold sat at correct
  simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
    correct,exists_eq_left']
  have s := h.updateAt (j+1) (f x) (by omega)
  rw [PairGraph.bounded_num H _ _ _ (by omega) _ s.w]
  have correct' (z : Num V) := read _ x z (s.updateAt (j+2) z (by omega)) (by simp [OldInduction.old])
  unfold sat at correct'
  simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
    correct',exists_eq_left']
  apply P.spec _ _ _ _ _ (f x) (g x) y <;>
    simp (disch := omega) only [update_self,update_of_ne,OldInduction.old,h.w,eq]

def init (H : HeadData V) (a b c d : Num V) :=
  update (update (update (update (fun _ : ℕ => NatPlus.wObj H)
    2 (OldInduction.old H a)) 3 (OldInduction.old H b)) 6 (OldInduction.old H c)) 7 (OldInduction.old H d)

theorem ready (H : HeadData V) (a b c d i : Num V) :
    Ready H a b i (update (init H a b c d) 0 (OldInduction.old H i)) := by
  constructor <;> simp [init,OldInduction.old,NatPlus.wObj]

theorem by_eq (N : Naturals H) (d : Term H a b f) (e : Term H a b g)
    (base : f N.zero = g N.zero) (step : ∀ i, f i = g i → f (N.S i) = g (N.S i)) :
    ∀ i, f i = g i := by
  obtain ⟨p,m,u⟩ := d 4 le_rfl
  obtain ⟨q,n,v⟩ := e 4 le_rfl
  refine BareNumbers.induction H N (bounded 4 1 (.and p q))
    (.bd _ _ (by decide) (.both m n)) (init H a b a b) (fun i => f i = g i) ?_ base step
  intro i
  have s := ready H a b a b i
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ s.w]
  have l (z : Num V) := u _ i z (s.updateAt 4 z le_rfl) (by simp [OldInduction.old])
  have r (z : Num V) := v _ i z (s.updateAt 4 z le_rfl) (by simp [OldInduction.old])
  unfold sat at l r
  simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
    l,r,exists_eq_left']
  exact eq_comm

theorem zero_add (B : Arithmetic H N) : ∀ x, B.plus N.zero x = x := by
  apply by_eq N (Term.binary B.addDef (fst H N.zero N.zero) (arg H _ _)) (arg H _ _)
  · exact B.add_zero _
  · intro x l; simp only [B.add_step,l]

theorem succ_add (B : Arithmetic H N) (x : Num V) :
    ∀ y, B.plus (N.S x) y = N.S (B.plus x y) := by
  apply by_eq N (Term.binary B.addDef (fst H (N.S x) x) (arg H _ _))
    ((Term.binary B.addDef (snd H _ _) (arg H _ _)).succ N)
  · simp only [B.add_zero]
  · intro y l; simp only [B.add_step,l]

theorem add_comm (B : Arithmetic H N) (x : Num V) :
    ∀ y, B.plus x y = B.plus y x := by
  apply by_eq N (Term.binary B.addDef (fst H x x) (arg H _ _))
    (Term.binary B.addDef (arg H _ _) (fst H _ _))
  · rw [zero_add B,B.add_zero]
  · intro y l; rw [succ_add B,B.add_step,l]

theorem add_assoc (B : Arithmetic H N) (x y : Num V) :
    ∀ z, B.plus (B.plus x y) z = B.plus x (B.plus y z) := by
  apply by_eq N (Term.binary B.addDef (Term.binary B.addDef (fst H x y) (snd H _ _)) (arg H _ _))
    (Term.binary B.addDef (fst H _ _) (Term.binary B.addDef (snd H _ _) (arg H _ _)))
  · rw [B.add_zero,B.add_zero]
  · intro z l; rw [B.add_step,B.add_step,B.add_step,l]

theorem succ_mul (B : Arithmetic H N) (x : Num V) :
    ∀ y, B.times (N.S x) y = B.plus (B.times x y) y := by
  apply by_eq N (Term.binary B.mulDef (fst H (N.S x) x) (arg H _ _))
    (Term.binary B.addDef (Term.binary B.mulDef (snd H _ _) (arg H _ _)) (arg H _ _))
  · rw [B.mul_zero,B.mul_zero,B.add_zero]
  · intro y l
    rw [B.mul_step,B.mul_step,l,B.add_step,B.add_step,add_assoc B,add_assoc B,add_comm B y x]

def sq (B : Arithmetic H N) (i : Num V) := B.times i i
def mid (B : Arithmetic H N) (i : Num V) := B.plus (sq B i) i

theorem sq_zero (B : Arithmetic H N) : sq B N.zero = N.zero := B.mul_zero N.zero
theorem sq_next (B : Arithmetic H N) (i : Num V) :
    sq B (N.S i) = N.S (B.plus (mid B i) i) := by
  unfold mid sq
  rw [B.mul_step,succ_mul B,B.add_step]

section Order
variable [LinearOrder (Num V)]
  (co : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)

include co

theorem first (N : Naturals H) (x : Num V) : N.zero ≤ x :=
  le_of_not_gt (fun l => N.zero_min _ ((co _ _).mp l))

theorem grows (N : Naturals H) (x : Num V) : x < N.S x := (co _ _).mpr (N.positive x)

theorem lt_step (N : Naturals H) (x y : Num V) : x < N.S y ↔ x ≤ y := by
  rw [← not_lt,co,co,← N.cut y x,not_not]

theorem step_le (N : Naturals H) (x y : Num V) : N.S x ≤ y ↔ x < y := by
  rw [← not_lt,lt_step co N,not_le]

theorem strictly (N : Naturals H) (d : Term H a b f)
    (jump : ∀ i, f i < f (N.S i)) : StrictMono f := by
  obtain ⟨p,m,u⟩ := d 4 le_rfl
  intro i
  let q := bounded 4 1 (.and p (.imp (bel 6 0) (bel 7 4)))
  have mq : Matrix false q := .bd _ _ (by decide) (.both m (Val.imp_matrix (.mem _ _) (.mem _ _)))
  let P := fun j => i < j → f i < f j
  have spec (j : Num V) :
      q.Real (part V) (fun _ => True)
        (update (init H a b i (f i)) 0 (OldInduction.old H j)) (fun _ _ => False) ↔ P j := by
    have s := ready H a b i (f i) j
    unfold q
    rw [PairGraph.bounded_num H _ _ _ (by decide) _ s.w]
    have l (z : Num V) := u _ j z (s.updateAt 4 z le_rfl) (by simp [OldInduction.old])
    unfold sat at l
    simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
      l,exists_eq_left',real_imp]
    simp (disch := decide) only [init,bel,Real,update_self,update_of_ne,P,co]
    rfl
  have all : ∀ j, P j := by
    apply BareNumbers.induction H N q mq _ P spec
    · exact fun l => (l.not_ge (first co N i)).elim
    · intro j prev l
      rcases ((lt_step co N i j).mp l).lt_or_eq with m|rfl
      · exact (prev m).trans (jump _)
      · exact jump _
  exact fun {j} => all j

theorem advances (N : Naturals H) (d : Term H a b f)
    (jump : ∀ i, f i < f (N.S i)) : ∀ i, i ≤ f i := by
  obtain ⟨p,m,u⟩ := d 4 le_rfl
  let q := bounded 4 1 (.and p (.neg (bel 4 0)))
  have mq : Matrix false q := .bd _ _ (by decide) (.both m (.neg (.mem _ _)))
  refine BareNumbers.induction H N q mq (init H a b a b) (fun i => i ≤ f i) ?_
    (first co N _) (fun i prev => (step_le co N _ _).mpr (prev.trans_lt (jump _)))
  intro i
  have s := ready H a b a b i
  unfold q
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ s.w]
  have l (z : Num V) := u _ i z (s.updateAt 4 z le_rfl) (by simp [OldInduction.old])
  unfold sat at l
  simp only [Real,show ∀ z : Num V, PairGraph.oldNum H z = OldInduction.old H z from fun _ => rfl,
    l,exists_eq_left']
  rw [← not_lt,co]
  simp (disch := decide) only [bel,Real,update_self,update_of_ne]
  rfl

theorem interval (N : Naturals H) (d : Term H a b f)
    (jump : ∀ i, f i < f (N.S i)) {z : Num V} (lo : f N.zero ≤ z) :
    ∃ i, f i ≤ z ∧ z < f (N.S i) := by
  obtain ⟨p,m,u⟩ := d 4 le_rfl
  let q := bounded 4 1 (.and p (bel 6 4))
  have mq : Matrix false q := .bd _ _ (by decide) (.both m (.mem _ _))
  have spec (i : Num V) :
      q.Real (part V) (fun _ => True)
        (update (init H a b z z) 0 (OldInduction.old H i)) (fun _ _ => False) ↔ z < f i := by
    have s := ready H a b z z i
    unfold q
    rw [PairGraph.bounded_num H _ _ _ (by decide) _ s.w]
    have l (v : Num V) := u _ i v (s.updateAt 4 v le_rfl) (by simp [OldInduction.old])
    unfold sat at l
    simp only [Real,show ∀ v : Num V, PairGraph.oldNum H v = OldInduction.old H v from fun _ => rfl,
      l,exists_eq_left']
    rw [co]
    simp (disch := decide) only [init,bel,Real,update_self,update_of_ne]
    rfl
  obtain ⟨s,r,e⟩ := HeadRec.collect H q mq _ (fun i => z < f i) spec
  have test (i : Num V) : Mem V i.val s ↔ z < f i := Iff.of_eq (congrFun e i)
  obtain ⟨x,h,bad⟩ := regular H s
    ⟨_,(test (N.S z)).mpr ((grows co N z).trans_le (advances co N d jump _))⟩
  let i : Num V := ⟨x,r x h⟩
  have m : z < f i := (test i).mp h
  rcases N.pred i with l|⟨j,l⟩
  · exact ((l ▸ m : z < f N.zero).not_ge lo).elim
  refine ⟨j,le_of_not_gt (fun t => bad j.val ?_ ((test _).mpr t)),by rwa [l]⟩
  exact (co j i).mp (l ▸ grows co N j)

end Order

open Classical in
noncomputable def code (B : Arithmetic H N) (x y : Num V) : Num V :=
  if Mem V x.val y.val then B.plus (sq B y) x else B.plus (mid B x) y

section
variable [LinearOrder (Num V)]
  (co : ∀ i j : Num V, i < j ↔ Mem V i.val j.val)

include co

theorem add_jump (B : Arithmetic H N) (x y : Num V) :
    B.plus x y < B.plus x (N.S y) := by rw [B.add_step]; exact grows co N _

theorem add_strict (B : Arithmetic H N) (x : Num V) : StrictMono (B.plus x) :=
  strictly co N (Term.binary B.addDef (fst H x x) (arg H _ _)) (add_jump co B x)

theorem add_le (B : Arithmetic H N) (x y : Num V) : x ≤ B.plus x y := by
  have l := (add_strict co B x).monotone (first co N y)
  rwa [B.add_zero] at l

theorem add_exists (B : Arithmetic H N) (x z : Num V) (l : x ≤ z) : ∃ y, B.plus x y = z := by
  obtain ⟨y,lo,hi⟩ := interval co N (Term.binary B.addDef (fst H x x) (arg H _ _))
    (add_jump co B x) (z := z) (by rwa [B.add_zero])
  rw [B.add_step,lt_step co N] at hi
  exact ⟨y,le_antisymm lo hi⟩

theorem sq_jump (B : Arithmetic H N) (i : Num V) : sq B i < sq B (N.S i) := by
  rw [sq_next]
  exact lt_of_le_of_lt ((add_le co B (sq B i) i).trans (add_le co B _ i)) (grows co N _)

omit co [LinearOrder (Num V)] in
theorem sq_term (B : Arithmetic H N) : Term H N.zero N.zero (sq B) :=
  Term.binary B.mulDef (arg H _ _) (arg H _ _)

theorem sq_strict (B : Arithmetic H N) : StrictMono (sq B) :=
  strictly co N (sq_term B) (sq_jump co B)

theorem sq_dom (B : Arithmetic H N) (i : Num V) : i ≤ sq B i :=
  advances co N (sq_term B) (sq_jump co B) i

theorem sq_band (B : Arithmetic H N) (z : Num V) :
    ∃ i, sq B i ≤ z ∧ z < sq B (N.S i) :=
  interval co N (sq_term B) (sq_jump co B) (by rw [sq_zero]; exact first co N _)

theorem code_lt (B : Arithmetic H N) {x y : Num V} (l : x < y) :
    code B x y = B.plus (sq B y) x := if_pos ((co _ _).mp l)

theorem code_ge (B : Arithmetic H N) {x y : Num V} (l : y ≤ x) :
    code B x y = B.plus (mid B x) y := if_neg (fun e => l.not_gt ((co _ _).mpr e))

theorem code_band (B : Arithmetic H N) (x y : Num V) :
    sq B (max x y) ≤ code B x y ∧ code B x y < sq B (N.S (max x y)) := by
  rcases lt_or_ge x y with l|l
  · rw [code_lt co B l,max_eq_right l.le,sq_next]
    exact ⟨add_le co B _ _,((add_strict co B (sq B y) l).trans_le
      (add_le co B (mid B y) y)).trans (grows co N _)⟩
  · rw [code_ge co B l,max_eq_left l,sq_next,lt_step co N]
    exact ⟨(add_le co B _ _).trans (add_le co B _ _),(add_strict co B _).monotone l⟩

theorem code_ge_max (B : Arithmetic H N) (x y : Num V) : max x y ≤ code B x y :=
  (sq_dom co B _).trans (code_band co B x y).1

theorem code_onto (B : Arithmetic H N) (z : Num V) : ∃ x y, code B x y = z := by
  obtain ⟨i,l,u⟩ := sq_band co B z
  rcases lt_or_ge z (mid B i) with t|t
  · obtain ⟨x,e⟩ := add_exists co B _ _ l
    have m : x < i := (add_strict co B (sq B i)).lt_iff_lt.mp (e.trans_lt t)
    exact ⟨x,i,(code_lt co B m).trans e⟩
  · obtain ⟨y,e⟩ := add_exists co B _ _ t
    rw [sq_next,lt_step co N] at u
    have m : y ≤ i := (add_strict co B (mid B i)).le_iff_le.mp (e.trans_le u)
    exact ⟨i,y,(code_ge co B m).trans e⟩

theorem band_le (B : Arithmetic H N) {x y u v : Num V} (l : code B x y ≤ code B u v) :
    max x y ≤ max u v := by
  have low := (code_band co B x y).1
  have hi := (code_band co B u v).2
  exact (lt_step co N _ _).mp ((sq_strict co B).lt_iff_lt.mp ((low.trans l).trans_lt hi))

theorem code_below_mid (B : Arithmetic H N) (x y : Num V) :
    code B x y < mid B (max x y) ↔ x < y := by
  rcases lt_or_ge x y with l|l
  · rw [code_lt co B l,max_eq_right l.le]
    exact iff_of_true (add_strict co B _ l) l
  · rw [code_ge co B l,max_eq_left l]
    exact iff_of_false (add_le co B _ _).not_gt l.not_gt

theorem code_inj (B : Arithmetic H N) {x y u v : Num V} (l : code B x y = code B u v) :
    x = u ∧ y = v := by
  have e := le_antisymm (band_le co B l.le) (band_le co B l.ge)
  have t : x < y ↔ u < v := by rw [← code_below_mid co B x y,l,e,code_below_mid co B]
  rcases lt_or_ge x y with h|h
  · have m := t.mp h
    rw [max_eq_right h.le,max_eq_right m.le] at e
    rw [code_lt co B h,code_lt co B m,e] at l
    exact ⟨(add_strict co B _).injective l,e⟩
  · have m := le_of_not_gt (mt t.mpr h.not_gt)
    rw [max_eq_left h,max_eq_left m] at e
    rw [code_ge co B h,code_ge co B m,e] at l
    exact ⟨e,(add_strict co B _).injective l⟩
end

noncomputable def pairing (H : HeadData V) (N : Naturals H) (B : Arithmetic H N) : Pairing H N B := by
  letI := numOrder H
  have co := num_lt H
  choose l r eq using code_onto co B
  refine ⟨code B,l,r,?_,?_,eq,?_,?_,?_⟩
  · exact fun x y => (code_inj co B (eq (code B x y))).1
  · exact fun x y => (code_inj co B (eq (code B x y))).2
  · exact fun x y => ((le_max_left x y).trans (code_ge_max co B x y)).not_gt
  · exact fun x y => ((le_max_right x y).trans (code_ge_max co B x y)).not_gt
  exact fun x y => ⟨fun h => (code_lt co B ((co _ _).mpr h)).symm,
    fun h => (code_ge co B (le_of_not_gt (mt (co _ _).mp h))).symm⟩

#print axioms by_eq
#print axioms interval
#print axioms code_onto
#print axioms code_inj
#print axioms pairing

end OmegaY.PTO.Gap.Thin.BarePair
