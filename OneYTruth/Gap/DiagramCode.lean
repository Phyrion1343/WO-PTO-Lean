import OneYTruth.Gap.FiniteBits

/-!
# Coding an internal diagram by one numerical list

The first k positions of an address hold indices of the source tuple.
The width itself is the marker. Position k holds the source endpoint,
position k+1 the target endpoint or the width for an edge to the cut,
and position k+2 the band. A zero digit at the address asserts the
edge. No addressing scheme for the entire external order is required.
-/
namespace OmegaY.PTO.Gap.Thin.DiagramCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode FiniteBits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
    {H : HeadData V} {A : Raw (Tests V)} {k r : ℕ}
    [LinearOrder (Num V)] {n : Num V}

def index (n : Num V) (x : Option (Ix n)) :=
  match x with
  | none => n
  | some j => j.val

def addr (A : Raw (Tests V)) (j : Fin r) (t : Form k n) (u : Ix n)
    (v : Option (Ix n)) : Num V :=
  cons A k (fun i => index n (t i)) (A.pair u.val
    (A.pair (index n v) (A.pair (Sentence.num A j.val) A.zero)))

def get (A : Raw (Tests V)) (x : Num V) (i : ℕ) := Digit A x (Sentence.num A i)

theorem coord (A : Raw (Tests V)) (j : Fin r) (t : Form k n) (u : Ix n)
    (v : Option (Ix n)) (i : Fin k) :
    get A (addr A j t u v) i.val = index n (t i) := cons_read A _ _ _

theorem left (A : Raw (Tests V)) (j : Fin r) (t : Form k n) (u : Ix n)
    (v : Option (Ix n)) :
    get A (addr A j t u v) k = u.val :=
  (cons_tail A _ _ 0).trans (at_zero A _ _)

theorem right (A : Raw (Tests V)) (j : Fin r) (t : Form k n) (u : Ix n)
    (v : Option (Ix n)) :
    get A (addr A j t u v) (k+1) = index n v :=
  (cons_tail A _ _ 1).trans ((at_succ A _ _ 0).trans (at_zero A _ _))

theorem band (A : Raw (Tests V)) (j : Fin r) (t : Form k n) (u : Ix n)
    (v : Option (Ix n)) :
    get A (addr A j t u v) (k+2) = Sentence.num A j.val :=
  (cons_tail A _ _ 2).trans ((at_succ A _ _ 1).trans ((at_succ A _ _ 0).trans (at_zero A _ _)))

def Storage (A : Raw (Tests V)) (d : InternalHull.Diagram k r n) (v : Num V) :=
  (∀ j t x y, Digit A v (addr A j t x (some y)) = A.zero ↔ d.inner j t x y) ∧
  (∀ j t x, Digit A v (addr A j t x none) = A.zero ↔ d.ends j t x)

def Coded (A : Raw (Tests V)) (n : Num V) (d : InternalHull.Diagram k r n) :=
  ∃ v, Storage A d v

def decode (A : Raw (Tests V)) (n : Num V) (v : Num V) :
    InternalHull.Diagram k r n where
  inner j t x y := Digit A v (addr A j t x (some y)) = A.zero
  ends j t x := Digit A v (addr A j t x none) = A.zero

theorem stored (A : Raw (Tests V)) (n : Num V) (v : Num V) :
    Coded A n (decode A n v : InternalHull.Diagram k r n) :=
  ⟨v,fun _ _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem Storage.eq {d : InternalHull.Diagram k r n} {v : Num V} (s : Storage A d v) :
    decode A n v = d := by
  cases d with
  | mk a b =>
    exact congrArg₂ InternalHull.Diagram.mk
      (funext fun j => funext fun t => funext fun u => funext fun y => propext (s.1 j t u y))
      (funext fun j => funext fun t => funext fun u => propext (s.2 j t u))

theorem enumeration (A : Raw (Tests V)) (n : Num V) (d : InternalHull.Diagram k r n) :
    Coded A n d ↔ ∃ v, decode A n v = d := by
  constructor
  · rintro ⟨v,h⟩; exact ⟨v,h.eq⟩
  · rintro ⟨v,rfl⟩; exact stored _ _ _

theorem index_le (n : Num V) (u : Option (Ix n)) : index n u ≤ n := by
  cases u with
  | none => exact le_rfl
  | some x => exact x.property.le

variable (h : KeyDecode.Numbers A)

include h in
theorem bound (p : BoundedPair A) (n : Num V) (k r : ℕ) :
    ∃ b, ∀ (j : Fin r) (t : Form k n) (u : Ix n) (v : Option (Ix n)), addr A j t u v < b := by
  let m := max (A.S n) (Sentence.num A r)
  have low : n < m := (h.step _).trans_le (le_max_left _ _)
  have band (j : Fin r) : Sentence.num A j.val < m :=
    (h.numerals j.isLt).trans_le (le_max_right _ _)
  have zero : A.zero < m := (le_of_not_gt fun l => h.zero n ((h.agree _ _).mpr l)).trans_lt low
  obtain ⟨b₁,e₁⟩ := p m
  obtain ⟨b₂,e₂⟩ := p (max m b₁)
  obtain ⟨b₃,e₃⟩ := p (max m b₂)
  obtain ⟨b,e⟩ := cons_bound p (max m b₃) k
  refine ⟨b,fun j t u v => e _ _ (fun i => ((index_le _ (t i)).trans_lt low).trans_le
    (le_max_left _ _)) (lt_of_lt_of_le ?_ (le_max_right _ _))⟩
  refine e₃ _ _ ((u.property.trans low).trans_le (le_max_left _ _))
    (lt_of_lt_of_le ?_ (le_max_right _ _))
  exact e₂ _ _ (((index_le _ v).trans_lt low).trans_le (le_max_left _ _))
    ((e₁ _ _ (band j) zero).trans_le (le_max_right _ _))

#print axioms enumeration
#print axioms bound
end OmegaY.PTO.Gap.Thin.DiagramCode
