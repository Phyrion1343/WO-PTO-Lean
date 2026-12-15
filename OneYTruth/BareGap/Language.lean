import OneYTruth.BareGap.Effective
import OneYTruth.BareGap.Fibre

/-! A first-order language for the finitely many local geometric tests. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}

namespace Syntax
open Transfer Fml
variable {W : ℕ → N → N → Prop} {P : N → Prop}


structure Names (r : ℕ) where
  width : ℕ
  mark : ℕ
  edge : Fin r → ℕ
  work : ℕ
  step : ℕ
  state : ℕ
  root : ℕ
  child : ℕ
  sub : ℕ
  dom : ℕ

structure View (L : Names r) (R : RawModel W) where
  width : N → N
  state : N → N
  root : N → N
  w : W L.width = fun x y => width x = y
  s : W L.state = fun x y => state x = y
  b : W L.root = fun x y => root x = y

variable {L : Names r} {R : RawModel W} (J : View L R)

def View.board (J : View L R) : Board N r where
  width := J.width
  mark := fun z => W L.mark z z
  edge := fun z i a x y => W (L.edge i) z (R.pair a (R.pair x y))
  work := fun z t h => W L.work z (R.pair t h)

inductive Op | width | state | root | succ | get
def Op.name (L : Names r) : Op → ℕ
  | .width => L.width
  | .state => L.state
  | .root => L.root
  | .succ => Raw.succIndex
  | .get => Raw.lookupIndex
def Op.act (J : View L R) : Op → N → N
  | .width => J.width
  | .state => J.state
  | .root => J.root
  | .succ => R.M.S
  | .get => R.lookup

theorem op_ok (i : Op) (x y : N) : W (i.name L) x y ↔ y = i.act J x := by
  cases i <;> simp [Op.name,Op.act,J.w,J.s,J.b,R.succ_graph,R.lookup_graph,R.s,eq_comm]

inductive E
  | var (i : Fin 20)
  | zero
  | app (i : Op) (a : E)
  | pair (a b : E)

def val (J : View L R) (σ : ℕ → N) : E → N
  | .var i => σ i.val
  | .zero => 0
  | .app i a => i.act J (val J σ a)
  | .pair a b => R.pair (val J σ a) (val J σ b)

theorem fresh (σ : ℕ → N) {m : ℕ} (h : 20 ≤ m) (z : N) (a : E) :
    val J (Function.update σ m z) a = val J σ a := by
  induction a with
  | var i => simp [val,show i.val ≠ m by omega]
  | zero => rfl
  | app i a ih => simp [val,ih]
  | pair a b ia ib => simp [val,ia,ib]

def packF (x y o : ℕ) : Fml :=
  (.and (.rel Raw.fstIndex o x) (.rel Raw.sndIndex o y))

theorem real_pack (R : RawModel W) (σ : ℕ → N) (x y o : ℕ) :
    (packF x y o).Real W P σ ↔ σ o = R.pair (σ x) (σ y) := by
  simp only [packF,Real,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨a,b⟩
    rw [a,b,R.pair_unpair]
  · intro a
    rw [a,R.left_pair,R.right_pair]
    trivial

def rep (L : Names r) : E → ℕ → ℕ → Fml
  | .var i, o, _ => .eq o i.val
  | .zero, o, _ => .rel Raw.zeroIndex o o
  | .app i a, o, m => .ex m ((rep L a m (m+1)).and (.rel (i.name L) m o))
  | .pair a b, o, m => .ex m (.ex (m+1) ((rep L a m (m+2)).and
    ((rep L b (m+1) (m+2)).and (packF m (m+1) o))))

theorem pure_rep (L : Names r) (a : E) (o m : ℕ) : (rep L a o m).Pure := by
  induction a generalizing o m <;> simp_all [rep,packF,Fml.Pure]

theorem real_rep (a : E) (σ : ℕ → N) {o m : ℕ} (h : o < m) (k : 20 ≤ m) :
    (rep L a o m).Real W P σ ↔ σ o = val J σ a := by
  induction a generalizing σ o m with
  | var i => simp [rep,Real,val]
  | zero => simp [rep,Real,val,R.zero_graph,R.z]
  | app i a ih =>
    simp (disch := omega) [rep,Real,ih,op_ok J,fresh J,val]
  | pair a b ia ib =>
    simp (disch := omega) [rep,Real,real_pack R,ia,ib,fresh J,val]

def atom (L : Names r) (t : Option ℕ) (a b : E) : Fml :=
  .ex 20 (.ex 21 ((rep L a 20 22).and ((rep L b 21 22).and
    (match t with | none => .eq 20 21 | some i => .rel i 20 21))))

theorem pure_atom (L : Names r) (t : Option ℕ) (a b : E) : (atom L t a b).Pure := by
  cases t <;> simp [atom,Fml.Pure,pure_rep]

theorem real_test (i : ℕ) (a b : E) (σ : ℕ → N) :
    (atom L (some i) a b).Real W P σ ↔ W i (val J σ a) (val J σ b) := by
  simp (disch := decide) [atom,Real,real_rep J,fresh J]

theorem real_eq (a b : E) (σ : ℕ → N) :
    (atom L none a b).Real W P σ ↔ val J σ a = val J σ b := by
  simp (disch := decide) [atom,Real,real_rep J,fresh J]


def conj : List Fml → Fml
  | [] => .eq 0 0
  | a::l => a.and (conj l)

theorem pure_conj (l : List Fml) : (conj l).Pure ↔ ∀ a ∈ l, a.Pure := by
  induction l <;> simp_all [conj,Fml.Pure]

theorem real_conj (l : List Fml) (σ : ℕ → N) :
    (conj l).Real W P σ ↔ ∀ a ∈ l, a.Real W P σ := by
  induction l <;> simp_all [conj,Real]

def every (f : Fin r → Fml) := conj ((List.finRange r).map f)
def someF (f : Fin r → Fml) := (every fun i => (f i).neg).neg

theorem pure_every (f : Fin r → Fml) : (every f).Pure ↔ ∀ i, (f i).Pure := by
  simp [every,pure_conj]
theorem pure_some (f : Fin r → Fml) : (someF f).Pure ↔ ∀ i, (f i).Pure := by
  simp [someF,Fml.Pure,pure_every]
theorem real_every (f : Fin r → Fml) (σ : ℕ → N) :
    (every f).Real W P σ ↔ ∀ i, (f i).Real W P σ := by
  simp [every,real_conj]
theorem real_some (f : Fin r → Fml) (σ : ℕ → N) :
    (someF f).Real W P σ ↔ ∃ i, (f i).Real W P σ := by
  simp [someF,Real,real_every]

def flag (p : Prop) [Decidable p] : Fml := if p then .eq 0 0 else .neg (.eq 0 0)
theorem pure_flag (p : Prop) [Decidable p] : (flag p).Pure := by
  unfold flag
  split <;> simp [Fml.Pure]
theorem real_flag (p : Prop) [Decidable p] (σ : ℕ → N) : (flag p).Real W P σ ↔ p := by
  by_cases h : p <;> simp [flag,h,Real]

def num : ℕ → E
  | 0 => .zero
  | m+1 => .app .succ (num m)
theorem val_num (m : ℕ) (σ : ℕ → N) : val J σ (num m) = Start.numeral R.M m := by
  induction m <;> simp_all [num,val,Op.act,Start.numeral]

#print axioms real_test
end Syntax

end OneY.PairPTO.ACA.Geo.Mixed
