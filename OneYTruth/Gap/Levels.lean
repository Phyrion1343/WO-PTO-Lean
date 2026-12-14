import OneYTruth.Gap.Head

/-!
# The first-order formula for a constructible history

The history is the graph i ↦ (L_i,(V_i,T_i)) through an inclusive
ordinal cutoff. V_i codes the available finite valuations, T_i the
pairs (formula, valuation) where satisfaction holds. The three local
tests below must be filled by an actual syntax and valuation coding.
Neither successor existence nor either direction of Def is a parameter.
-/
namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop}

/-- Free object slots of the three membership-language macros.
* row(4,5,6) checks the valuation domain and all Tarski clauses.
* params(8,9,12,13) checks a formula and parameter assignment over
  the old domain and valuation set. Membership in 9 is also checked.
* change(8,9,12,13,14,15) checks substituting element 14 for the
  distinguished free variable of 12 in 13, yielding assignment 15.
None may read the cutoff, the history, or a future domain. -/
structure Checks where
  row : Formula
  params : Formula
  change : Formula
  rowPure : Matrix false row
  paramsPure : Matrix false params
  changePure : Matrix false change
  rowSlots : ∀ i, row.free false i → i = 4 ∨ i = 5 ∨ i = 6
  paramsSlots : ∀ i, params.free false i → i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 13
  changeSlots : ∀ i, change.free false i → i = 8 ∨ i = 9 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15

/-- The exact semantic interface of the checker. All three predicates
are local, with no access to a candidate subset or its future row. -/
structure Local (U : Type) where
  row : U → U → U → Prop
  params : U → U → U → U → Prop
  change : U → U → U → U → U → U → Prop

structure Reads (C : Checks) (V : ℕ → U → U → Prop) (L : Local U) : Prop where
  row : ∀ {D σ ζ}, C.row.Real V D σ ζ ↔ L.row (σ 4) (σ 5) (σ 6)
  params : ∀ {D σ ζ}, C.params.Real V D σ ζ ↔ L.params (σ 8) (σ 9) (σ 12) (σ 13)
  change : ∀ {D σ ζ}, C.change.Real V D σ ζ ↔
    L.change (σ 8) (σ 9) (σ 12) (σ 13) (σ 14) (σ 15)

/-- Check the *actual* graph element z, not just some entry decoded
from the graph. Auxiliary witnesses are not fields of the history. -/
def triple (z i a v t : ℕ) : Formula :=
  let m := z+i+a+v+t+1
  let n := m+1
  .ex m (.ex n (.and (Graph.pair z i m)
    (.and (Graph.pair m a n) (Graph.pair n v t))))

def atRow (i a v t : ℕ) : Formula :=
  let z := i+a+v+t+2
  .ex z (.and (bel z 1) (triple z i a v t))

def through (i : ℕ) : Formula := alt (bel i 0) (.eq i 0)
def vacant (x : ℕ) : Formula := .all (x+1) (.neg (bel (x+1) x))

/-- j is the immediate predecessor of i among ordinals. -/
def before (j i : ℕ) : Formula :=
  let u := j+i+1
  .and (bel j i) (.all u (.imp (bel u i) (alt (bel u j) (.eq u j))))

def clean : Formula :=
  .all 16 (.imp (bel 16 1) (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.and (through 3) (triple 16 3 4 5 6)))))))

def total : Formula :=
  .all 3 (.imp (through 3) (.ex 4 (.ex 5 (.ex 6 (atRow 3 4 5 6)))))

def single : Formula :=
  .all 8 (.all 9 (.all 10 (.imp (atRow 3 8 9 10)
    (.and (.eq 8 4) (.and (.eq 9 5) (.eq 10 6))))))

def limit : Formula :=
  .imp (.and (.neg (vacant 3)) (.neg (.ex 7 (before 7 3))))
    (.all 11 (iffF (bel 11 4) (.ex 7 (.and (bel 7 3)
      (.ex 8 (.ex 9 (.ex 10 (.and (atRow 7 8 9 10) (bel 11 8)))))))))

def legal (C : Checks) : Formula := .and (bel 13 9) C.params

/-- The proposed new subset has exactly the indicated old members. -/
def defines (C : Checks) : Formula :=
  .all 14 (iffF (bel 14 11) (.and (bel 14 8) (.ex 15
    (.and (bel 15 9) (.and C.change (Graph.entry 10 12 15))))))

def definability (C : Checks) : Formula :=
  .and (.all 11 (.imp (bel 11 4) (.ex 12 (.ex 13 (.and (legal C) (defines C))))))
    (.all 12 (.all 13 (.imp (legal C) (.ex 11 (.and (bel 11 4) (defines C))))))

def successor (C : Checks) : Formula :=
  .all 7 (.imp (before 7 3) (.all 8 (.all 9 (.all 10
    (.imp (atRow 7 8 9 10) (definability C))))))

def checkRow (C : Checks) : Formula :=
  .and (through 3) (.and single (.and C.row
    (.and (.imp (vacant 3) (vacant 4)) (.and limit (successor C)))))

def rows (C : Checks) : Formula :=
  .all 3 (.all 4 (.all 5 (.all 6 (.imp (atRow 3 4 5 6) (checkRow C)))))

/-- Slots 0,1,2 are η, H, L_η respectively. The last row is checked
even though there need be no certified level after it. -/
def history (C : Checks) : Formula :=
  .and (ordSet 0) (.and clean (.and total (.and (rows C)
    (.ex 5 (.ex 6 (atRow 0 2 5 6))))))

theorem triple_first (z i a v t : ℕ) : (triple z i a v t).firstOrder := by
  simp only [triple,firstOrder,Graph.pair_first,and_self]

theorem atRow_first (i a v t : ℕ) : (atRow i a v t).firstOrder := by
  simp [atRow,bel,firstOrder,triple_first]

theorem history_first (C : Checks) : (history C).firstOrder := by
  simp [history,ordSet,transSet,clean,total,rows,checkRow,single,limit,successor,
    definability,legal,defines,before,vacant,through,alt,bel,iffF,Formula.all,Formula.imp,
    firstOrder,atRow_first,triple_first,Graph.entry_first,C.rowPure.first,
    C.paramsPure.first,C.changePure.first]

section Semantics
variable (V)

def Triple (z i a v t : U) :=
  ∃ m n, Graph.Pair V z i m ∧ Graph.Pair V m a n ∧ Graph.Pair V n v t

def Row (H i a v t : U) := ∃ z, Mem V z H ∧ Triple V z i a v t
def Through (η i : U) := Mem V i η ∨ i = η
def Vacant (x : U) := ∀ u, ¬ Mem V u x
def Before (j i : U) := Mem V j i ∧ ∀ u, Mem V u i → Mem V u j ∨ u = j
def Clean (η H : U) := ∀ z, Mem V z H → ∃ i a v t, Through V η i ∧ Triple V z i a v t
def Total (η H : U) := ∀ i, Through V η i → ∃ a v t, Row V H i a v t
def Single (H i a v t : U) := ∀ b w s, Row V H i b w s → b = a ∧ w = v ∧ s = t
def Limit (H i a : U) :=
  (¬ Vacant V i) ∧ (¬∃ j, Before V j i) →
    ∀ x, Mem V x a ↔ ∃ j, Mem V j i ∧ ∃ b w s, Row V H j b w s ∧ Mem V x b

variable (L : Local U)

def Legal (b w f p : U) := Mem V p w ∧ L.params b w f p
def Defines (b w s f p x : U) :=
  ∀ y, Mem V y x ↔ Mem V y b ∧ ∃ q, Mem V q w ∧ L.change b w f p y q ∧ Graph.Entry V s f q

def Def (a b w s : U) :=
  (∀ x, Mem V x a → ∃ f p, Legal V L b w f p ∧ Defines V L b w s f p x) ∧
  (∀ f p, Legal V L b w f p → ∃ x, Mem V x a ∧ Defines V L b w s f p x)

def Successor (H i a : U) :=
  ∀ j, Before V j i → ∀ b w s, Row V H j b w s → Def V L a b w s

def CheckRow (η H i a v t : U) :=
  Through V η i ∧ Single V H i a v t ∧ L.row a v t ∧
    (Vacant V i → Vacant V a) ∧ Limit V H i a ∧ Successor V L H i a

def Rows (η H : U) := ∀ i a v t, Row V H i a v t → CheckRow V L η H i a v t

def History (η H a : U) :=
  Head.Ord V η ∧ Clean V η H ∧ Total V η H ∧ Rows V L η H ∧ ∃ v t, Row V H η a v t

end Semantics

theorem triple_real (z i a v t : ℕ) :
    (triple z i a v t).Real V D σ ζ ↔ Triple V (σ z) (σ i) (σ a) (σ v) (σ t) := by
  simp (disch := omega) only [triple,Triple,Real,Graph.pair_real,update_self,update_of_ne]

theorem atRow_real (i a v t : ℕ) :
    (atRow i a v t).Real V D σ ζ ↔ Row V (σ 1) (σ i) (σ a) (σ v) (σ t) := by
  simp (disch := omega) only [atRow,Row,Real,triple_real,bel,Mem,update_self,update_of_ne]

theorem vacant_real (i : ℕ) :
    (vacant i).Real V D σ ζ ↔ Vacant V (σ i) := by
  simp (disch := omega) only [vacant,Vacant,real_all,Real,bel,Mem,update_self,update_of_ne]

theorem before_real (j i : ℕ) :
    (before j i).Real V D σ ζ ↔ Before V (σ j) (σ i) := by
  simp (disch := omega) only [before,Before,real_all,real_imp,real_alt,Real,bel,Mem,
    update_self,update_of_ne]

theorem through_real (i : ℕ) :
    (through i).Real V D σ ζ ↔ Through V (σ 0) (σ i) := real_alt

theorem clean_real : clean.Real V D σ ζ ↔ Clean V (σ 0) (σ 1) := by
  simp (disch := decide) only [clean,Clean,real_all,real_imp,Real,triple_real,through_real,
    bel,Mem,update_self,update_of_ne]

theorem total_real : total.Real V D σ ζ ↔ Total V (σ 0) (σ 1) := by
  simp (disch := decide) only [total,Total,real_all,real_imp,Real,atRow_real,through_real,
    update_self,update_of_ne]

theorem single_real : single.Real V D σ ζ ↔ Single V (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) := by
  simp (disch := decide) only [single,Single,real_all,real_imp,Real,atRow_real,update_self,
    update_of_ne]

theorem limit_real : limit.Real V D σ ζ ↔ Limit V (σ 1) (σ 3) (σ 4) := by
  simp (disch := decide) only [limit,Limit,real_all,real_imp,real_iffF,Real,before_real,
    vacant_real,atRow_real,bel,Mem,update_self,update_of_ne]

namespace Reads
variable {C : Checks} {L : Local U} (h : Reads C V L)
include h

theorem legal_real :
    (legal C).Real V D σ ζ ↔ Legal V L (σ 8) (σ 9) (σ 12) (σ 13) :=
  and_congr Iff.rfl h.params

theorem defines_real :
    (defines C).Real V D σ ζ ↔ Defines V L (σ 8) (σ 9) (σ 10) (σ 12) (σ 13) (σ 11) := by
  simp (disch := decide) only [defines,Defines,real_all,real_iffF,Real,Graph.entry_real,h.change,
    bel,Mem,update_self,update_of_ne]

theorem def_real :
    (definability C).Real V D σ ζ ↔ Def V L (σ 4) (σ 8) (σ 9) (σ 10) := by
  simp (disch := decide) only [definability,Def,real_all,real_imp,Real,h.legal_real,
    h.defines_real,bel,Mem,update_self,update_of_ne]

theorem successor_real :
    (successor C).Real V D σ ζ ↔ Successor V L (σ 1) (σ 3) (σ 4) := by
  simp (disch := decide) only [successor,Successor,real_all,real_imp,atRow_real,
    before_real,h.def_real,update_self,update_of_ne]

theorem check_real :
    (checkRow C).Real V D σ ζ ↔ CheckRow V L (σ 0) (σ 1) (σ 3) (σ 4) (σ 5) (σ 6) := by
  simp only [checkRow,CheckRow,Real,through_real,single_real,h.row,real_imp,vacant_real,
    limit_real,h.successor_real]

theorem rows_real : (rows C).Real V D σ ζ ↔ Rows V L (σ 0) (σ 1) := by
  simp (disch := decide) only [rows,Rows,real_all,real_imp,atRow_real,h.check_real,
    update_self,update_of_ne]

end Reads

theorem history_real {C : Checks} {L : Local U} (h : Reads C V L) :
    (history C).Real V D σ ζ ↔ History V L (σ 0) (σ 1) (σ 2) := by
  simp (disch := decide) only [history,History,Real,Head.ord_real,clean_real,total_real,
    h.rows_real,atRow_real,update_self,update_of_ne]


/-- Evaluation in a fixed first-order assignment suffices for any
membership matrix. This eliminates the auxiliary second sort even for
the three checker macros, before proving their intended meanings. -/
private def eval (V : ℕ → U → U → Prop) (p : Formula) (σ : ℕ → U) :=
  p.Real V (fun _ => True) σ (fun _ _ => False)

private theorem eval_iff {p : Formula} (hp : p.firstOrder) {τ : ℕ → U}
    (scope : ∀ i, p.free false i → σ i = τ i) :
    p.Real V D σ ζ ↔ eval V p τ := by
  have h : p.Real V D σ ζ ↔ p.Real V D τ ζ :=
    (Ren.identity p).transfer scope (fun _ _ => rfl)
  exact h.trans ((p.forget_real hp V D (fun _ => False) τ ζ).trans
    (p.forget_real hp V (fun _ => True) (fun _ => False) τ (fun _ _ => False)).symm)

def localTests (C : Checks) (V : ℕ → U → U → Prop) : Local U where
  row a v t := eval V C.row (fun j => if j = 4 then a else if j = 5 then v else t)
  params b w f p := eval V C.params
    (fun j => if j = 8 then b else if j = 9 then w else if j = 12 then f else p)
  change b w f p x q := eval V C.change (fun j => if j = 8 then b else if j = 9 then w
    else if j = 12 then f else if j = 13 then p else if j = 14 then x else q)

theorem reads (C : Checks) (V : ℕ → U → U → Prop) : Reads C V (localTests C V) := by
  constructor
  · intro D σ ζ
    simp only [localTests]
    apply eval_iff C.rowPure.first
    intro i h
    rcases C.rowSlots i h with rfl|rfl|rfl <;> rfl
  · intro D σ ζ
    simp only [localTests]
    apply eval_iff C.paramsPure.first
    intro i h
    rcases C.paramsSlots i h with rfl|rfl|rfl|rfl <;> rfl
  · intro D σ ζ
    simp only [localTests]
    apply eval_iff C.changePure.first
    intro i h
    rcases C.changeSlots i h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem history_iff (C : Checks) :
    (history C).Real V D σ ζ ↔ History V (localTests C V) (σ 0) (σ 1) (σ 2) :=
  history_real (reads C V)

theorem history_agree (C : Checks) {τ : ℕ → U} {Z : (U → Prop) → Prop} {e : ℕ → U → Prop}
    (a : σ 0 = τ 0) (b : σ 1 = τ 1) (c : σ 2 = τ 2) :
    (history C).Real V D σ ζ ↔ (history C).Real V Z τ e := by
  rw [history_iff,history_iff,a,b,c]

/-- For any particular old row, two sets with the same defining pair
have identical members. Only extensionality is used to identify them. -/
theorem def_iff (L : Local U) (a b w s : U)
    (ext : ∀ x y, (∀ z, Mem V z x ↔ Mem V z y) → x = y) (h : Def V L a b w s) (x : U) :
    Mem V x a ↔ ∃ f p, Legal V L b w f p ∧ Defines V L b w s f p x := by
  refine ⟨h.1 x,?_⟩
  rintro ⟨f,p,l,hx⟩
  obtain ⟨y,m,hy⟩ := h.2 f p l
  exact ext y x (fun z => (hy z).trans (hx z).symm) ▸ m

theorem output_unique {L : Local U} {η H x y : U}
    (h : History V L η H x) (k : History V L η H y) : x = y := by
  obtain ⟨v,t,a⟩ := h.2.2.2.2
  obtain ⟨w,s,b⟩ := k.2.2.2.2
  exact ((h.2.2.2.1 η x v t a).2.1 y w s b).1.symm


section Free
private theorem double_uses (z x y i : ℕ) :
    (Graph.double z x y).free false i ↔ i = z ∨ i = x ∨ i = y := by
  simp [Graph.double,Graph.both,Graph.either,Formula.all,Formula.imp,free]
  omega

private theorem pair_uses (z x y i : ℕ) :
    (Graph.pair z x y).free false i ↔ i = z ∨ i = x ∨ i = y := by
  simp [Graph.pair,free,double_uses]
  omega

private theorem entry_uses (f x y i : ℕ) :
    (Graph.entry f x y).free false i ↔ i = f ∨ i = x ∨ i = y := by
  simp [Graph.entry,free,pair_uses]
  omega

private theorem triple_uses (z j a v t i : ℕ) :
    (triple z j a v t).free false i ↔ i = z ∨ i = j ∨ i = a ∨ i = v ∨ i = t := by
  simp [triple,free,pair_uses]
  omega

private theorem row_uses (j a v t i : ℕ) :
    (atRow j a v t).free false i ↔ i = 1 ∨ i = j ∨ i = a ∨ i = v ∨ i = t := by
  simp [atRow,bel,free,triple_uses]
  omega

private theorem def_slots (C : Checks) (i : ℕ) :
    (definability C).free false i → i = 4 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
  by_cases e : i = 4 ∨ i = 8 ∨ i = 9 ∨ i = 10
  · exact fun _ => e
  intro h
  have pr := C.paramsSlots i
  have ch := C.changeSlots i
  simp [definability,legal,defines,Formula.all,Formula.imp,iffF,bel,free,entry_uses] at h
  have p : C.params.free false i → i = 12 ∨ i = 13 := fun a => by have := pr a; omega
  have c : C.change.free false i → i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 :=
    fun a => by have := ch a; omega
  by_cases a : C.params.free false i <;> by_cases b : C.change.free false i <;>
    simp [a,b] at h p c <;> omega

private theorem rows_slots (C : Checks) (i : ℕ) :
    (rows C).free false i → i = 0 ∨ i = 1 := by
  have r := C.rowSlots i
  have d := def_slots C i
  intro h
  simp [rows,checkRow,single,limit,successor,before,vacant,through,alt,bel,iffF,
    Formula.all,Formula.imp,free,row_uses] at h
  by_cases a : C.row.free false i <;> by_cases b : (definability C).free false i <;>
    simp [a,b] at h r d <;> omega

theorem history_slots (C : Checks) : ∀ i, (history C).free false i → i = 0 ∨ i = 1 ∨ i = 2 := by
  intro i h
  have r := rows_slots C i
  simp [history,ordSet,transSet,clean,total,through,alt,bel,Formula.all,
    Formula.imp,free,row_uses,triple_uses] at h
  by_cases a : (rows C).free false i <;> simp [a] at h r <;> omega
end Free

#print axioms history_slots
#print axioms history_first
#print axioms history_real
#print axioms history_iff
#print axioms history_agree
#print axioms def_iff
#print axioms output_unique

end OmegaY.PTO.Gap.Thin.Levels
