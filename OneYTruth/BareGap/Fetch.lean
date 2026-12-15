import OneYTruth.BareGap.Apply

/-! The union of the preceding rows and the masked current row, with a strict lexicographic guard on the requested clock. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

def alt (p q : F 0 (r+1) 3) := p.neg.imp q

theorem alt_iff (p q : F 0 (r+1) 3) :
    B.holds v (alt p q) ↔ B.holds v p ∨ B.holds v q := by
  change (¬B.holds v p → B.holds v q) ↔ _
  tauto

theorem allowed_alt {i : Fin (r+1)} {p q : F 0 (r+1) 3} (a : Allowed i p)
    (b : Allowed i q) : Allowed i (alt p q) := ⟨⟨a,True.intro⟩,b⟩

def ask (i : Fin (r+1)) := F.ex .ord 0 (query i)

theorem ask_spec {x : Vec (Obj A)} (i : Fin (r+1))
    (m : ∀ j : Fin 3, regular B v j.val (x j)) :
    B.holds v (ask i) ↔ hit B i (v.ord 1) (v.ord 2) x := by
  rw [ask,F.ex_ord]
  exact exists_congr fun a => (query_spec (B:=B) (i:=i)
    (v:={v with ord := update v.ord 0 a}) (x:=x) m).trans (by simp)

theorem allowed_ask (i j : Fin (r+1)) (u : j ≤ i) : Allowed i (ask j) := by
  apply allowed_ex _; apply allowed_set _; apply allowed_set _; apply allowed_set _
  apply allowed_both (F.rename_earlier _ _ _ (allowed_eq i))
  apply allowed_both (F.rename_earlier _ _ _ (allowed_eq i))
  exact allowed_both (F.rename_earlier _ _ _ (allowed_eq i)) u

def stack (i : Fin (r+1)) (p : F 0 (r+1) 3) : List (Fin (r+1)) → F 0 (r+1) 3
  | [] => p
  | j :: l => if j < i then alt (ask j) (stack i p l) else stack i p l

theorem allowed_stack {i : Fin (r+1)} {p : F 0 (r+1) 3} (a : Allowed i p)
    (l : List (Fin (r+1))) : Allowed i (stack i p l) := by
  induction l with
  | nil => exact a
  | cons j l ih =>
    rw [stack]; split
    · exact allowed_alt (allowed_ask i j (le_of_lt ‹_›)) ih
    exact ih

theorem stack_spec {x : Vec (Obj A)} (i : Fin (r+1)) (p : F 0 (r+1) 3)
    (m : ∀ j : Fin 3, regular B v j.val (x j)) (l : List (Fin (r+1))) :
    B.holds v (stack i p l) ↔ B.holds v p ∨
      ∃ j ∈ l, j < i ∧ hit B j (v.ord 1) (v.ord 2) x := by
  induction l with
  | nil => simp [stack]
  | cons j l ih =>
    simp only [stack,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split
    · rw [alt_iff,ask_spec _ m,ih]; tauto
    rw [ih]; tauto

def member (x y : ℕ) : F 0 (r+1) 3 := belong.rename (Script.Form.args x y)

theorem member_spec {x y : ℕ} {s t : Obj A} (a : regular B v x s) (b : regular B v y t) :
    B.holds v (member x y) ↔ SetTree.mem s t := by
  rw [member,F.rename_spec]
  apply exactMem
  · simpa [regular,represents,Script.Form.args,Val.subst] using a
  simpa [regular,represents,Script.Form.args,Val.subst] using b

def earlier (x t : Keys 1 (Obj A)) : Prop :=
  SetTree.mem (x 0) (t 0) ∨ x 0 = t 0 ∧ SetTree.mem (x 1) (t 1)

def testTime : F 0 (r+1) 3 := alt (member 0 3) ((eqAt 0 3).both (member 1 4))

def fetch (i : Fin (r+1)) (p : F 0 (r+1) 3) :=
  testTime.both (alt ((eqAt 0 3).both (ask i)) (stack i p (List.finRange _)))

def history (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin (r+1)) (d e : O) (t : Keys 1 (Obj A))
    (E : Lex (Keys 1 (Obj A)) → Obj A → Prop)
    (s : Lex (Keys 1 (Obj A))) (z : Obj A) :=
  earlier (ofLex s) t ∧
    ((ofLex s 0 = t 0 ∧ hit B i d e ![ofLex s 0,ofLex s 1,z]) ∨ E s z ∨ ∃ j < i, hit B j d e ![ofLex s 0,ofLex s 1,z])

theorem allowed_fetch {i : Fin (r+1)} {p : F 0 (r+1) 3} (a : Allowed i p) :
    Allowed i (fetch i p) := by
  refine allowed_both (allowed_alt ?_ (allowed_both ?_ ?_)) (allowed_alt (allowed_both ?_ (allowed_ask i i le_rfl)) (allowed_stack a _))
  · exact F.rename_earlier _ _ _ (allowed_mem i)
  · exact F.rename_earlier _ _ _ (allowed_eq i)
  · exact F.rename_earlier _ _ _ (allowed_mem i)
  exact F.rename_earlier _ _ _ (allowed_eq i)

set_option maxHeartbeats 850000 in
theorem fetch_spec {i : Fin (r+1)} {p : F 0 (r+1) 3} {d e : O} {t : Keys 1 (Obj A)}
    {E : Lex (Keys 1 (Obj A)) → Obj A → Prop} (a : Probe B p d e t E) :
    Probe B (fetch i p) d e t (history B i d e t E) := by
  intro w x l m h k s
  have s0 : regular B w 0 (x 0) := s 0
  have s1 : regular B w 1 (x 1) := s 1
  rw [fetch,F.holds_both,testTime,alt_iff,F.holds_both,member_spec s0 h,
    eqAt_spec s0 h,member_spec s1 k,alt_iff,F.holds_both,eqAt_spec s0 h,ask_spec _ s,stack_spec _ _ s,a w x l m h k s,l,m]
  simp only [List.mem_finRange,true_and]
  have eq : ![x 0,x 1,x 2] = x := by funext j; fin_cases j <;> rfl
  refine and_congr Iff.rfl (or_congr (and_congr Iff.rfl ?_) (or_congr Iff.rfl ?_))
  · change _ ↔ hit B i d e ![x 0,x 1,x 2]
    rw [eq]
  change _ ↔ ∃ j < i, hit B j d e ![x 0,x 1,x 2]
  rw [eq]

#print axioms fetch_spec
end Packed
end OmegaY.PTO.Gap.Aux.Joint
