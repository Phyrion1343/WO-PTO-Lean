import OneYTruth.OmegaPTO.FairFacts
import OneY.PairPTO.SparseLeast

/-! Stable names and a fair schedule. Coordinate zero means top,
and n+1 means the point with birth name n. Index 0 of the encoded
keys therefore gives the permanent public all-top request. -/
namespace OmegaY.PTO.Fair
open Keys OneY.PairPTO Source Source.Code Sparse.Least
open scoped Classical
noncomputable section

variable {K r i j x y a b m n : Nat} {q t : Key K Nat}

def coord : Nat → WithTop Nat
  | 0 => ⊤
  | n+1 => ↑n

def unpack (K z : Nat) : Key K Nat := toLex fun i => coord (entry z i.val)

theorem unpack_zero (K : Nat) : unpack K 0 = high K Nat := by
  have e (j : Nat) : entry 0 j = 0 := by
    induction j with
    | zero => rfl
    | succ n ih => exact ih
  funext i
  simp [unpack,e,high,coord]

def number (q : Key K Nat) : Nat :=
  pack (fun j => if l : j < K then (WithTop.map Nat.succ (q ⟨j,l⟩)).untopD 0 else 0) K

theorem unpack_number (q : Key K Nat) : unpack K (number q) = q := by
  funext i
  simp only [unpack,number,Pi.toLex_apply,entry_pack _ i.isLt,dif_pos i.isLt]
  cases e : q i <;> rfl

structure Stage (K r : Nat) where
  n : Nat
  pos : Nat → Nat
  A : Facts K
  good : Good r n A
  slot : ∀ ⦃x⦄, x < n → pos x < n
  unique : ∀ ⦃x y⦄, x < n → y < n → pos x = pos y → x = y
  onto : ∀ ⦃i⦄, i < n → ∃ x, x < n ∧ pos x = i

def start (K r : Nat) : Stage K r :=
  ⟨2,id,seed K r,seed_good K r,fun _ l => l,fun _ _ _ _ e => e,fun i l => ⟨i,l,rfl⟩⟩

namespace Stage
variable (s : Stage K r)

def Before (x y : Nat) := x < s.n ∧ y < s.n ∧ s.pos x < s.pos y
def Held (i : Nat) (q : Key K Nat) (x y : Nat) : Prop :=
  x < s.n ∧ y < s.n ∧ (∀ j (z : Nat), q j = ↑z → z < s.n) ∧
  s.A i (mapKey s.pos q) (s.pos x) (s.pos y)

def skeleton : Source.Stage 1 :=
  ⟨s.n, Prices.full, Prices.full_valid _ _,s.pos,fun {_} l => s.slot l,fun {_ _} l a => s.unique l a,fun {_} l => s.onto l⟩

structure Move (s : Stage K r) where
  i : Nat
  q : Key K Nat
  x : Nat
  y : Nat
  ok : s.Held i q x y

namespace Move
variable {s : Stage K r} (d : Move s)
def c := s.pos d.x
def u := s.pos d.y
def key := mapKey s.pos d.q
def act : Request := ⟨0,d.x,d.x,d.y⟩

theorem cu : d.c < d.u := (s.good.valid d.ok.2.2.2).2.2.1
theorem un : d.u < s.n := s.slot d.ok.2.1

theorem valid : s.skeleton.Edge d.act.k d.act.p d.act.c d.act.u :=
  ⟨Nat.zero_lt_succ _,d.ok.1,⟨d.ok.1,d.ok.2.1,d.cu⟩,le_rfl⟩

def result : Stage K r where
  n := s.n+(d.u-d.c)
  pos := s.skeleton.newPos d.act
  A := fire s.A d.i d.key d.c d.u
  good := s.good.fire d.ok.2.2.2
  slot := fun _ l => (s.skeleton.fire _ d.valid).slot l
  unique := fun _ _ l h => (s.skeleton.fire _ d.valid).unique l h
  onto := fun _ h => (s.skeleton.fire _ d.valid).onto h

theorem grows : s.n < d.result.n := Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt d.cu)

theorem position (l : x < s.n) : d.result.pos x = old d.c d.u (s.pos x) :=
  s.skeleton.pos_old _ d.valid l

theorem stable (l : x < s.n) (h : y < s.n) :
    d.result.Before x y ↔ s.Before x y := by
  unfold Before
  rw [d.position l,d.position h,(old_strict d.c d.u).lt_iff_lt]
  simp only [l,h,l.trans d.grows,h.trans d.grows,true_and]

theorem keeps (h : s.Held j t x y) : d.result.Held j t x y := by
  obtain ⟨a,b,f,e⟩ := h
  refine ⟨a.trans d.grows,b.trans d.grows,fun v z l => (f v z l).trans d.grows,?_⟩
  have eq : mapKey d.result.pos t = mapKey (old d.c d.u) (mapKey s.pos t) := by
    funext i
    cases l : t i with
    | top => simp [mapKey,l]
    | coe z => simp [mapKey,l,d.position (f i z l)]
  rw [eq,d.position a,d.position b]
  exact s.good.preserve e

def read := s.skeleton.read d.act
theorem copied (h : s.Before x d.y) : d.read x < d.result.n ∧ d.result.pos (d.read x) = s.pos x :=
  ⟨s.skeleton.read_lt _ d.valid h,s.skeleton.pos_read _ d.valid h⟩

end Move
end Stage
end
end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Stage.Move.keeps