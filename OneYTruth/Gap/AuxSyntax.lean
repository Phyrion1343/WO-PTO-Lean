import OneYTruth.Gap.Continuations
import OneYTruth.ACA.Henkin
import Mathlib.Tactic.DeriveCountable

/-!
# Three-sorted language of the auxiliary calculus

K+1 stage coordinates, r recursive symbols and a common padding bound
m for each of the three parameter lists. The common bound can be
increased for a finite extension. There is no predicate variable and
no primitive equality on reals. Names in a ground sequent are natural
numbers of each sort, distinct from the variables bound in the syntax.
-/
namespace OmegaY.PTO.Gap.Aux
open Function
variable {K r m : ℕ} {N R O : Type}

inductive Kind where
  | num | set | ord
  deriving DecidableEq, Countable

structure Args (m : ℕ) (N R O : Type) where
  num : Fin m → N
  real : Fin m → R
  ord : Fin m → O
  deriving Countable

abbrev Keys (K : ℕ) (O : Type) := Fin (K+1) → O
abbrev Vars (m : ℕ) := Args m ℕ ℕ ℕ

inductive Atom (K r m : ℕ) where
  | bot
  | numEq (x y : ℕ)
  | test (i x y : ℕ)
  | mem (x X : ℕ)
  | same (x y : ℕ)
  | below (x y : ℕ)
  | legal (u : Keys K ℕ)
  | past (u t : Keys K ℕ)
  | call (i : Fin r) (u : Keys K ℕ) (v : Vars m)
  deriving Countable

inductive F (K r m : ℕ) where
  | atom (a : Atom K r m)
  | imp (p q : F K r m)
  | all (k : Kind) (x : ℕ) (p : F K r m)
  deriving Countable

/-- A raw named structure. Admissibility axioms, including the order
laws, are handled as sentences. This also permits the term model with
unquotiented names and equality predicates. -/
structure Frame (K r m : ℕ) (N R O : Type) where
  eqN : N → N → Prop
  test : ℕ → N → N → Prop
  mem : N → R → Prop
  eqO : O → O → Prop
  lt : O → O → Prop
  rel : Fin r → Keys K O → Args m N R O → Prop

structure Val (N R O : Type) where
  num : ℕ → N
  real : ℕ → R
  ord : ℕ → O

abbrev Names := Val ℕ ℕ ℕ

namespace Val

def arg (v : Val N R O) (u : Vars m) : Args m N R O :=
  ⟨v.num ∘ u.num,v.real ∘ u.real,v.ord ∘ u.ord⟩

def subst (v : Val N R O) (σ : Names) : Val N R O :=
  ⟨v.num ∘ σ.num,v.real ∘ σ.real,v.ord ∘ σ.ord⟩

def write (v : Names) : Kind → ℕ → ℕ → Names
  | .num,x,y => {v with num := update v.num x y}
  | .set,x,y => {v with real := update v.real x y}
  | .ord,x,y => {v with ord := update v.ord x y}

def value (v : Names) : Kind → ℕ → ℕ
  | .num => v.num
  | .set => v.real
  | .ord => v.ord

def ident : Names := ⟨id,id,id⟩

@[simp] theorem val_write (v : Names) (s t : Kind) (x y i : ℕ) :
    (v.write s x y).value t i = if s = t ∧ i = x then y else v.value t i := by
  cases s <;> cases t <;> simp [value,write,update_apply]

@[simp] theorem subst_id (v : Val N R O) : v.subst ident = v := rfl
@[simp] theorem id_subst (v : Names) : ident.subst v = v := rfl

theorem subst_write (v σ : Names) (s : Kind) (x y : ℕ) :
    v.subst (σ.write s x y) = (v.subst σ).write s x (v.value s y) := by
  cases s <;> simp only [write,subst,value,comp_update]

theorem subst_subst (v : Val N R O) (σ τ : Names) :
    (v.subst σ).subst τ = v.subst (σ.subst τ) := rfl

end Val

namespace Frame
variable (B : Frame K r m N R O)

def legal (t : Keys K O) :=
  ∀ i j, i ≤ j → B.lt (t i) (t j) ∨ B.eqO (t i) (t j)

def earlier (u t : Keys K O) :=
  ∃ i, (∀ j, j < i → B.eqO (u j) (t j)) ∧ B.lt (u i) (t i)

def atom (v : Val N R O) : Atom K r m → Prop
  | .bot => False
  | .numEq x y => B.eqN (v.num x) (v.num y)
  | .test i x y => B.test i (v.num x) (v.num y)
  | .mem x X => B.mem (v.num x) (v.real X)
  | .same x y => B.eqO (v.ord x) (v.ord y)
  | .below x y => B.lt (v.ord x) (v.ord y)
  | .legal u => B.legal (v.ord ∘ u)
  | .past u t => B.legal (v.ord ∘ u) ∧ B.earlier (v.ord ∘ u) (v.ord ∘ t)
  | .call i u a => B.rel i (v.ord ∘ u) (v.arg a)

def holds (B : Frame K r m N R O) (v : Val N R O) : F K r m → Prop
  | .atom a => B.atom v a
  | .imp p q => B.holds v p → B.holds v q
  | .all .num x p => ∀ n, B.holds {v with num := update v.num x n} p
  | .all .set x p => ∀ a, B.holds {v with real := update v.real x a} p
  | .all .ord x p => ∀ o, B.holds {v with ord := update v.ord x o} p

def valid (p : F K r m) := ∀ v, B.holds v p

theorem all_names (A : Frame K r m ℕ ℕ ℕ) (v : Names) (s : Kind) (x : ℕ) (p : F K r m) :
    A.holds v (.all s x p) ↔ ∀ y, A.holds (v.write s x y) p := by
  cases s <;> rfl

end Frame

namespace F

def bot : F K r m := .atom .bot
def neg (p : F K r m) := p.imp bot
def both (p q : F K r m) := (p.imp q.neg).neg
def iff (p q : F K r m) := (p.imp q).both (q.imp p)
def ex (s : Kind) (x : ℕ) (p : F K r m) := (all s x p.neg).neg

variable (B : Frame K r m N R O) (v : Val N R O)

@[simp] theorem holds_bot : ¬ B.holds v bot := id
@[simp] theorem holds_neg (p : F K r m) : B.holds v p.neg ↔ ¬ B.holds v p := Iff.rfl
@[simp] theorem holds_both (p q : F K r m) :
    B.holds v (p.both q) ↔ B.holds v p ∧ B.holds v q := by
  simp [both,Frame.holds]
@[simp] theorem holds_iff (p q : F K r m) :
    B.holds v (p.iff q) ↔ (B.holds v p ↔ B.holds v q) := by
  rw [iff,holds_both,Frame.holds,Frame.holds]
  exact iff_iff_implies_and_implies.symm
@[simp] theorem ex_num (x : ℕ) (p : F K r m) :
    B.holds v (ex .num x p) ↔ ∃ n, B.holds {v with num := update v.num x n} p := by
  simp [ex,Frame.holds]
@[simp] theorem ex_set (x : ℕ) (p : F K r m) :
    B.holds v (ex .set x p) ↔ ∃ a, B.holds {v with real := update v.real x a} p := by
  simp [ex,Frame.holds]
@[simp] theorem ex_ord (x : ℕ) (p : F K r m) :
    B.holds v (ex .ord x p) ↔ ∃ o, B.holds {v with ord := update v.ord x o} p := by
  simp [ex,Frame.holds]

def shape : F K r m → Prices.Form K r ℕ
  | .atom (.call i u _) => .pred i u
  | .atom _ => .atom
  | .imp p q => .imp p.shape q.shape
  | .all _ _ p => .univ p.shape

def guarded (i : Fin r) (t : Keys K ℕ) : F K r m → F K r m
  | .atom (.call j u a) =>
    if j = i then (atom (.past u t)).both (.atom (.call j u a)) else .atom (.call j u a)
  | .atom a => .atom a
  | .imp p q => .imp (guarded i t p) (guarded i t q)
  | .all s x p => .all s x (guarded i t p)

theorem guard_shape (i : Fin r) (t : Keys K ℕ) (p : F K r m) :
    (p.guarded i t).shape = Continuations.expose i p.shape := by
  induction p with
  | atom a =>
    cases a <;> try rfl
    simp only [guarded,shape,Continuations.expose]
    split <;> rfl
  | imp p q u v => simp only [guarded,shape,Continuations.expose,u,v]
  | all s x p u => simp only [guarded,shape,Continuations.expose,u]

end F
#print axioms F.guard_shape
end OmegaY.PTO.Gap.Aux
