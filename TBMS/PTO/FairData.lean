import OneYTruth.PairPTO.Primrec
import TBMS.PTO.FairOrder

namespace TBMS.PTO.Fair.Code
open OneY.PairPTO
open OneY.PairPTO.Sparse.Code (tab tab_get)
open scoped Classical
noncomputable section

abbrev Atom := Nat × Nat × Nat
abbrev Data := Nat × List Nat × List Atom

def all (n : Nat) : List Atom :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun x =>
    (List.range n).map fun y => (i,x,y)

def trueAt (A : Facts) (a : Atom) := A a.1 a.2.1 a.2.2

def store (n : Nat) (p : Nat → Nat) (A : Facts) : Data :=
  (n,tab n p,(all n).filter fun a => decide (trueAt A a))

variable {L : Nat → Nat → Prop} {s : Stage L} {x y i j c u : Nat}

def data (s : Stage L) : Data := store s.n s.pos s.A

def pos (D : Data) (x : Nat) := D.2.1.getD x 0

def lookup (D : Data) : Facts := fun i x y => (i,x,y) ∈ D.2.2

theorem pos_data (h : x < s.n) : pos (data s) x = s.pos x := tab_get h

theorem listed (h : s.A i x y) : (i,x,y) ∈ (data s).2.2 := by
  obtain ⟨l,a,b⟩ := s.good.valid h
  exact List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨i,List.mem_range.mpr l,List.mem_flatMap.mpr
      ⟨x,List.mem_range.mpr (a.trans b),List.mem_map.mpr ⟨y,List.mem_range.mpr b,rfl⟩⟩⟩,
      decide_eq_true h⟩

theorem holds_of_mem {a : Atom} (h : a ∈ (data s).2.2) : trueAt s.A a :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem read_eq (s : Stage L) : lookup (data s) = s.A := by
  funext i x y
  exact propext ⟨fun h => holds_of_mem h,listed⟩

def enabled (D : Data) (i x y : Nat) :=
  x < D.1 ∧ y < D.1 ∧ lookup D i (pos D x) (pos D y)

theorem enabled_data : enabled (data s) i x y ↔ s.Held i x y := by
  unfold enabled Stage.Held
  rw [read_eq]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro b
  rw [pos_data a,pos_data b]

def update (L : Nat → Nat → Prop) (D : Data) (q c u : Nat) : Facts :=
  fun i x y =>
    (∃ a ∈ D.2.2, (x = old c u a.2.1 ∧ y = old c u a.2.2 ∧
        (i = a.1 ∨ (i < D.1+1 ∧ L i a.1))) ∨
      (i = a.1 ∧ x = a.2.1 ∧ y = a.2.2 ∧ y < u) ∨
      (i = a.1 ∧ x = a.2.1 ∧ y = old c u c ∧ a.2.2 = u ∧ L i q) ∨
      (∃ b ∈ D.2.2, i = a.1 ∧ i = b.1 ∧ a.2.2 = b.2.1 ∧
        x = old c u a.2.1 ∧ y = old c u b.2.2)) ∨
    (i < D.1+1 ∧ x = old c u (pos D 0) ∧ y = old c u (pos D 1))

theorem update_eq :
    update L (data s) i c u = Fire L s.A s.n (s.pos 0) (s.pos 1) i c u := by
  have ⟨_,a,b⟩ := s.good.valid s.pulse
  funext j x y
  apply propext
  unfold update
  rw [pos_data (show 0 < s.n by omega),pos_data (show 1 < s.n by omega)]
  constructor
  · rintro (⟨w,h,e⟩|⟨l,rfl,rfl⟩)
    · have g := holds_of_mem h
      unfold trueAt at g
      rcases e with ⟨rfl,rfl,rfl|⟨l,k⟩⟩|⟨rfl,rfl,rfl,l⟩|⟨rfl,rfl,rfl,l,k⟩|
        ⟨v,h',rfl,e,t,rfl,rfl⟩
      · exact .keep g
      · exact .weak g l k
      · exact .copy g l
      · rw [l] at g
        exact .endpoint g k
      · rw [t] at g
        have f := holds_of_mem h'
        unfold trueAt at f
        rw [← e] at f
        exact .trans g f
    · exact .publicEdge l
  · intro h
    cases h with
    | keep e => exact .inl ⟨_,listed e,.inl ⟨rfl,rfl,.inl rfl⟩⟩
    | weak e l k => exact .inl ⟨_,listed e,.inl ⟨rfl,rfl,.inr ⟨l,k⟩⟩⟩
    | copy e l => exact .inl ⟨_,listed e,.inr (.inl ⟨rfl,rfl,rfl,l⟩)⟩
    | endpoint e l => exact .inl ⟨_,listed e,.inr (.inr (.inl ⟨rfl,rfl,rfl,rfl,l⟩))⟩
    | trans e t => exact .inl ⟨_,listed e,.inr (.inr (.inr ⟨_,listed t,rfl,rfl,rfl,rfl,rfl⟩))⟩
    | publicEdge l => exact .inr ⟨l,rfl,rfl⟩

def insert (D : Data) (c u x : Nat) :=
  if x < D.1 then old c u (pos D x) else c + (x-D.1)

def applyMove (L : Nat → Nat → Prop) (D : Data) (q x y : Nat) :=
  let c := pos D x
  let u := pos D y
  store (D.1+(u-c)) (insert D c u) (update L D q c u)

theorem applyMove_eq (d : s.Move) :
    applyMove L (data s) d.q d.x d.y = data d.result := by
  simp only [applyMove,pos_data d.ok.1,pos_data d.ok.2.1,update_eq]
  have e : insert (data s) (s.pos d.x) (s.pos d.y) = d.result.pos := by
    funext x
    by_cases l : x < s.n
    · rw [insert,if_pos (show x < (data s).1 from l),pos_data l,d.position l]
      rfl
    · exact (if_neg (show ¬x < (data s).1 from l)).trans
        (if_neg (show ¬x < s.skeleton.width from l)).symm
  rw [e]
  rfl

def execute (L : Nat → Nat → Prop) (D : Data) (q x y : Nat) :=
  if enabled D q x y then applyMove L D q x y else applyMove L D 0 0 1

theorem execute_eq (w : Live L) (a : Source.Request) :
    execute L (data w.s) a.k a.c a.u = data (step w a).s := by
  unfold execute step choose
  rw [if_congr enabled_data rfl rfl]
  split
  · next h => exact applyMove_eq (s:=w.s) ⟨_,_,_,h⟩
  · exact applyMove_eq (s:=w.s) ⟨_,_,_,w.pulse⟩

end
end TBMS.PTO.Fair.Code
#print axioms TBMS.PTO.Fair.Code.execute_eq
