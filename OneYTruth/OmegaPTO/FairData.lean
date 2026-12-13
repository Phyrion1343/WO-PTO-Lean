import OneYTruth.OmegaPTO.FairSchedule
import OneYTruth.OmegaPTO.FairEnum

/-! Replace the proof-carrying sparse stage by a width, a permutation
table and a finite list of true positive atoms. Tests for updates search
only the previous finite list. -/
namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO
open OneY.PairPTO.Sparse.Code (tab tab_get)
open scoped Classical
noncomputable section

abbrev Atom := Nat × Nat × Nat × Nat
abbrev Data := Nat × List Nat × List Atom

def all (K r n : Nat) : List Atom :=
  (List.range r).flatMap fun i => (indices K n).flatMap fun k =>
    (List.range n).flatMap fun x => (List.range n).map fun y => (i,k,x,y)

def trueAt {K : Nat} (A : Facts K) (a : Atom) :=
  A a.1 (unpack K a.2.1) a.2.2.1 a.2.2.2

def store {K : Nat} (r n : Nat) (p : Nat → Nat) (A : Facts K) : Data :=
  (n,tab n p,(all K r n).filter fun a => decide (trueAt A a))

def data {K r : Nat} (s : Stage K r) : Data := store r s.n s.pos s.A

def pos (D : Data) (x : Nat) := D.2.1.getD x 0

def lookup (K : Nat) (D : Data) : Facts K := fun i q x y =>
  ∃ a ∈ D.2.2, a.1 = i ∧ unpack K a.2.1 = q ∧ a.2.2.1 = x ∧ a.2.2.2 = y

variable {K r x y i j c u : Nat} {s : Stage K r} {q t : Key K Nat}

theorem pos_data (h : x < s.n) : pos (data s) x = s.pos x := tab_get h

theorem listed (h : s.A i q x y) : (i,number q,x,y) ∈ (data s).2.2 := by
  obtain ⟨ir,f,l,b⟩ := s.good.valid h
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ?_⟩
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ir,List.mem_flatMap.mpr
      ⟨number q,covers f (l.trans b),List.mem_flatMap.mpr
        ⟨x,List.mem_range.mpr (l.trans b),List.mem_map.mpr ⟨y,List.mem_range.mpr b,rfl⟩⟩⟩⟩
  · simpa only [trueAt,unpack_number] using h

theorem holds_of_mem {a : Atom} (l : a ∈ (data s).2.2) : trueAt s.A a :=
  of_decide_eq_true (List.mem_filter.mp l).2

theorem read_eq (s : Stage K r) : lookup K (data s) = s.A := by
  funext i q x y
  apply propext
  constructor
  · rintro ⟨a,l,rfl,rfl,rfl,rfl⟩
    exact holds_of_mem l
  · intro h
    exact ⟨_,listed h,rfl,unpack_number _,rfl,rfl⟩

def enabled (K : Nat) (D : Data) (i : Nat) (q : Key K Nat) (x y : Nat) :=
  x < D.1 ∧ y < D.1 ∧ (∀ j (z : Nat), q j = ↑z → z < D.1) ∧
    lookup K D i (mapKey (pos D) q) (pos D x) (pos D y)

theorem key_data (h : ∀ j (z : Nat), q j = ↑z → z < s.n) :
    mapKey (pos (data s)) q = mapKey s.pos q := by
  funext j
  cases e : q j with
  | top => simp [mapKey,e]
  | coe z => simp [mapKey,e,pos_data (h j z e)]

theorem enabled_data : enabled K (data s) i q x y ↔ s.Held i q x y := by
  unfold enabled Stage.Held
  rw [read_eq]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro b
  apply and_congr_right
  intro h
  rw [key_data h,pos_data a,pos_data b]

def emits (i : Nat) (q : Key K Nat) (c u : Nat) (a : Atom)
    (j : Nat) (v : Key K Nat) (x y : Nat) : Prop :=
  let t := unpack K a.2.1
  let z := a.2.2.1
  let w := a.2.2.2
  a.1 = j ∧ ((x = old c u z ∧ y = old c u w ∧ v ≤ mapKey (old c u) t) ∨
    (x = z ∧ y = w ∧ w < u ∧ v ≤ t) ∨
    (x = z ∧ y = old c u c ∧ w = u ∧ Earlier j t i q ∧ v ≤ t))

def update (D : Data) (i : Nat) (q : Key K Nat) (c u : Nat) : Facts K :=
  fun j v x y => Fits v x ∧ ∃ a ∈ D.2.2, emits i q c u a j v x y

theorem update_eq :
    update (data s) i q c u = fire s.A i q c u := by
  funext j v x y
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,l,f⟩
    have h := holds_of_mem l
    unfold trueAt at h
    rcases f with ⟨rfl,⟨rfl,rfl,g⟩|⟨rfl,rfl,w,g⟩|⟨rfl,rfl,w,p,g⟩⟩
    · exact ⟨_,.retain h,g⟩
    · exact ⟨_,.internal h w,g⟩
    · rw [w] at h
      exact ⟨_,.endpoint h p,g⟩
  · rintro ⟨t,e,l⟩
    cases e with
    | retain h =>
      refine ⟨_,listed h,rfl,.inl ⟨rfl,rfl,?_⟩⟩
      simpa only [unpack_number] using l
    | internal h w =>
      refine ⟨_,listed h,rfl,.inr (.inl ⟨rfl,rfl,w,?_⟩)⟩
      simpa only [unpack_number] using l
    | endpoint h p =>
      refine ⟨_,listed h,rfl,.inr (.inr ⟨rfl,rfl,rfl,?_⟩)⟩
      simpa only [unpack_number] using And.intro p l

def insert (D : Data) (c u x : Nat) :=
  if x < D.1 then old c u (pos D x) else c + (x-D.1)

def applyMove (r : Nat) (D : Data) (i : Nat) (q : Key K Nat) (x y : Nat) :=
  let c := pos D x
  let u := pos D y
  store r (D.1+(u-c)) (insert D c u) (update D i (mapKey (pos D) q) c u)

theorem applyMove_eq (d : s.Move) :
    applyMove r (data s) d.i d.q d.x d.y = data d.result := by
  simp only [applyMove,pos_data d.ok.1,pos_data d.ok.2.1,key_data d.ok.2.2.1,update_eq]
  have e : insert (data s) (s.pos d.x) (s.pos d.y) = d.result.pos := by
    funext x
    by_cases l : x < s.n
    · rw [insert,if_pos (show x < (data s).1 from l),pos_data l,d.position l]
      rfl
    · exact (if_neg (show ¬x < (data s).1 from l)).trans
        (if_neg (show ¬x < s.skeleton.width from l)).symm
  rw [e]
  rfl

def execute (K r : Nat) (D : Data) (i p x y : Nat) :=
  if enabled K D i (unpack K p) x y then applyMove r D i (unpack K p) x y
  else applyMove r D 0 (high K Nat) 0 1

theorem execute_eq (w : Live K r) (a : Source.Request) :
    execute K r (data w.s) a.k a.p a.c a.u = data (step w a).s := by
  unfold execute step choose
  rw [if_congr enabled_data rfl rfl]
  split
  · next h => exact applyMove_eq (s:=w.s) ⟨_,_,_,_,h⟩
  · exact applyMove_eq (s:=w.s) ⟨_,_,_,_,w.pulse⟩

end
end OmegaY.PTO.Fair.Code
#print axioms OmegaY.PTO.Fair.Code.execute_eq