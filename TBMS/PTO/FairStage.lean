import TBMS.PTO.Levels
import OneY.PairPTO.SparseLeast

/-! Each event inserts a copy of the whole prefix up to u.
Taking one step of the static closure rules per event is enough:
each finite derivation will eventually be present simultaneously. -/
namespace TBMS.PTO.Fair
open OneY.PairPTO Source
open scoped Classical
noncomputable section
variable {L : Nat → Nat → Prop} {i j x y a b m n : Nat}
section
variable {c u : Nat}

abbrev old := Price.old

theorem old_strict (c u : Nat) : StrictMono (old c u) := fun _ _ h => Price.old_strict h
theorem old_lt (h : x < c) : old c u x = x := if_pos h
theorem old_ge (h : c ≤ x) : old c u x = x+(u-c) := if_neg h.not_gt
theorem old_cut (cu : c < u) : old c u c = u := by rw [old_ge le_rfl]; omega

abbrev Facts := Nat → Nat → Nat → Prop

structure Good (n : Nat) (A : Facts) : Prop where
  valid : ∀ {i x y}, A i x y → i < n ∧ x < y ∧ y < n

inductive Fire (L : Nat → Nat → Prop) (A : Facts) (n p E θ c u : Nat) : Facts
  | keep {i x y : Nat} : A i x y → Fire L A n p E θ c u i (old c u x) (old c u y)
  | copy {i x y : Nat} : A i x y → y < u → Fire L A n p E θ c u i x y
  | endpoint {i x : Nat} : A i x u → L i θ → Fire L A n p E θ c u i x (old c u c)
  | weak {i j x y : Nat} : A j x y → i < n+1 → L i j → Fire L A n p E θ c u i (old c u x) (old c u y)
  | trans {i x y z : Nat} : A i x y → A i y z → Fire L A n p E θ c u i (old c u x) (old c u z)
  | publicEdge {i : Nat} : i < n+1 → Fire L A n p E θ c u i (old c u p) (old c u E)

def seed : Facts := fun i x y => i = 0 ∧ x = 0 ∧ y = 1
theorem seed_good : Good 2 seed := by
  constructor
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  decide

theorem Good.fire {p E θ : Nat} {A : Facts} (h : Good n A)
    (q : A θ c u) (pub : A 0 p E) : Good (n+(u-c)) (Fire L A n p E θ c u) := by
  obtain ⟨_,l,un⟩ := h.valid q
  have g {a b : Nat} (ab : a < b) (bn : b < n) :
      old c u a < old c u b ∧ old c u b < n+(u-c) :=
    ⟨old_strict _ _ ab,by unfold old Price.old; split <;> omega⟩
  constructor
  intro i x y e
  cases e with
  | keep a =>
    obtain ⟨r,s,t⟩ := h.valid a
    exact ⟨by omega,g s t⟩
  | copy a _ =>
    obtain ⟨r,s,t⟩ := h.valid a
    exact ⟨by omega,s,by omega⟩
  | endpoint a _ =>
    obtain ⟨r,s,t⟩ := h.valid a
    rw [old_cut l]
    exact ⟨by omega,s,by omega⟩
  | weak a _ _ =>
    obtain ⟨_,s,t⟩ := h.valid a
    exact ⟨by omega,g s t⟩
  | trans a b =>
    obtain ⟨r,s,_⟩ := h.valid a
    obtain ⟨_,v,t⟩ := h.valid b
    exact ⟨by omega,g (s.trans v) t⟩
  | publicEdge _ =>
    obtain ⟨_,s,t⟩ := h.valid pub
    exact ⟨by omega,g s t⟩

end

structure Stage (L : Nat → Nat → Prop) where
  n : Nat
  pos : Nat → Nat
  A : Facts
  good : Good n A
  pulse : A 0 (pos 0) (pos 1)
  slot : ∀ ⦃x⦄, x < n → pos x < n
  unique : ∀ ⦃x y⦄, x < n → y < n → pos x = pos y → x = y
  onto : ∀ ⦃i⦄, i < n → ∃ x, x < n ∧ pos x = i

def start (L : Nat → Nat → Prop) : Stage L :=
  ⟨2,id,seed,seed_good,⟨rfl,rfl,rfl⟩,fun _ l => l,fun _ _ _ _ e => e,fun i l => ⟨i,l,rfl⟩⟩

namespace Stage
variable (s : Stage L)

def Before (x y : Nat) := x < s.n ∧ y < s.n ∧ s.pos x < s.pos y
def Held (q x y : Nat) : Prop := x < s.n ∧ y < s.n ∧ s.A q (s.pos x) (s.pos y)

def skeleton : Source.Stage 1 :=
  ⟨s.n, Prices.full, Prices.full_valid _ _,s.pos,fun {_} l => s.slot l,fun {_ _} l a => s.unique l a,fun {_} l => s.onto l⟩

structure Move (s : Stage L) where
  q : Nat
  x : Nat
  y : Nat
  ok : s.Held q x y

namespace Move
variable {s : Stage L} (d : Move s)
def c := s.pos d.x
def u := s.pos d.y
def act : Request := ⟨0,d.x,d.x,d.y⟩

theorem cu : d.c < d.u := (s.good.valid d.ok.2.2).2.1
theorem un : d.u < s.n := s.slot d.ok.2.1

theorem valid : s.skeleton.Edge d.act.k d.act.p d.act.c d.act.u :=
  ⟨Nat.zero_lt_succ _,d.ok.1,⟨d.ok.1,d.ok.2.1,d.cu⟩,le_rfl⟩

def result : Stage L where
  n := s.n+(d.u-d.c)
  pos := s.skeleton.newPos d.act
  A := Fire L s.A s.n (s.pos 0) (s.pos 1) d.q d.c d.u
  good := s.good.fire d.ok.2.2 s.pulse
  pulse := by
    obtain ⟨_,a,b⟩ := s.good.valid s.pulse
    change Fire L s.A s.n (s.pos 0) (s.pos 1) d.q d.c d.u 0 ((s.skeleton.fire d.act d.valid).pos 0) ((s.skeleton.fire d.act d.valid).pos 1)
    rw [s.skeleton.pos_old _ d.valid (show 0 < s.n by omega),
        s.skeleton.pos_old _ d.valid (show 1 < s.n by omega)]
    exact .keep s.pulse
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

theorem keeps (h : s.Held j x y) : d.result.Held j x y := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a.trans d.grows,b.trans d.grows,?_⟩
  rw [d.position a,d.position b]
  exact .keep e

def read := s.skeleton.read d.act
theorem copied (h : s.Before x d.y) : d.read x < d.result.n ∧ d.result.pos (d.read x) = s.pos x :=
  ⟨s.skeleton.read_lt _ d.valid h,s.skeleton.pos_read _ d.valid h⟩

end Move
end Stage
end
end TBMS.PTO.Fair
