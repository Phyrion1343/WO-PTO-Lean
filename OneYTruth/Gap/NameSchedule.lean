import OneYTruth.Gap.NameEvalDef
import OneYTruth.Gap.NameLate
import OneYTruth.Gap.EarlyCut
import OneYTruth.Gap.HistBound

/-! Three rows at each address. Row zero runs through every internal
formula depth, row one fixes the candidates, and row two compares
pairs of names. Membership uses the resulting equality table. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {k : ℕ} {B : Base} {i j : Ix k B}
    {s t u v : Sym k B} {n m d : Number B} {a b f g : Obj B}

abbrev History (k : ℕ) (B : Base) := At k B → Obj B → Prop
noncomputable section

def one (B : Base) := bump B.H (zNum B.H)
def two (B : Base) := bump B.H (one B)

def time (i : Ix k B) (r d : Number B) : At k B := toLex (i,toLex (r,d))
def syntaxKey (B : Base) (n : Number B) (f g : Obj B) :=
  pair B.H (pos B.H n) (pair B.H f g)
def childKey (s : Sym k B) (a : Obj B) := pair B.H (NameCode.pack B.H s) a
def eqKey (s t : Sym k B) := pair B.H (NameCode.pack B.H s) (NameCode.pack B.H t)

variable (R : History k B)

def value (i : Ix k B) (n d : Number B) (f g : Obj B) :=
  R (time i (zNum B.H) d) (syntaxKey B n f g)
def child (s t : Sym k B) :=
  R (time t.1 (one B) (zNum B.H)) (childKey s t.2)
def same (s t : Sym k B) :=
  R (time (max s.1 t.1) (two B) (zNum B.H)) (eqKey s t)
def member (s t : Sym k B) := ∃ u, child R u t ∧ same R s u

def initial (s t : Sym k B) :=
  ∃ i, t.1 = baseDigit B.H k i ∧ ∃ j, j < i ∧ s.1 = baseDigit B.H k j ∧
    Mem (part B.V) (EarlyOut B.H j s.2) (EarlyOut B.H i t.2)
def assign (s t : Sym k B) :=
  initial s t ∨ (Late B.H t.1 ∧ LateChild B.H t.1 (value R t.1) t.2 s)
def compare (s t : Sym k B) :=
  (∀ u, child R u s → ∃ v, child R v t ∧ same R u v) ∧
  (∀ v, child R v t → ∃ u, child R u s ∧ same R u v)

def first (i : Ix k B) (d : Number B) (x : Obj B) :=
  ∃ n f g, syntaxKey B n f g = x ∧ EvalBody B.H i n d f g (same R) (member R) (value R i)
def second (i : Ix k B) (x : Obj B) :=
  ∃ s a, childKey s a = x ∧ assign R s (i,a)
def third (x : Obj B) :=
  ∃ s t, eqKey s t = x ∧ compare R s t

def process (k : ℕ) : Hist.Body k := fun B p x R =>
  let i := (ofLex p).1
  let r := (ofLex (ofLex p).2).1
  let d := (ofLex (ofLex p).2).2
  (r = zNum B.H ∧ first R i d x) ∨ (r = one B ∧ second R i x) ∨
  (r = two B ∧ third R x)

theorem syntaxKey_eq {p q : Obj B} :
    syntaxKey B n f g = syntaxKey B m p q ↔ n = m ∧ f = p ∧ g = q := by
  constructor
  · intro h
    obtain ⟨e,b⟩ := pair_inj h
    exact ⟨pos_inj e,pair_inj b⟩
  rintro ⟨rfl,rfl,rfl⟩; rfl

theorem childKey_eq : childKey s a = childKey t b ↔ s = t ∧ a = b := by
  constructor
  · intro h
    obtain ⟨e,c⟩ := pair_inj h
    exact ⟨pack_inj B.H k e,c⟩
  rintro ⟨rfl,rfl⟩; rfl

theorem eqKey_eq : eqKey s t = eqKey u v ↔ s = u ∧ t = v := by
  constructor
  · intro h
    obtain ⟨e,c⟩ := pair_inj h
    exact ⟨pack_inj B.H k e,pack_inj B.H k c⟩
  rintro ⟨rfl,rfl⟩; rfl

def Solves := letI := numOrder B.H; ∀ i x, R i x ↔ process k B i x (prev R i)

theorem lt_one (B : Base) : cast B.H (zNum B.H) < cast B.H (one B) := bump_gt B.H _
theorem lt_two (B : Base) : cast B.H (one B) < cast B.H (two B) := bump_gt B.H _

end
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
