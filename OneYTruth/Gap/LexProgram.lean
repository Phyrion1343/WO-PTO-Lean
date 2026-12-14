import OneYTruth.Gap.Execution
import OneYTruth.Gap.Anchors
import OneYTruth.Gap.Uniform

/-!
# A concrete family of programs for all finite lexicographic powers

A direct test of the compiler interface. Given numeric digits with strict
lexicographic descent, each reply buys a new ticket at its new key. The
key may grow in every coordinate after the first differing one. The
separator is protected at every allocation, even for unused anchors.
No assumption of well-foundedness on the challenged order is used.
-/
namespace OmegaY.PTO.Gap.Heap.State
open OmegaY.Keys Anchors OmegaY.PTO.Gap.Heap.Append
variable {K L : ℕ} {X : Type} [LinearOrder X] {W : Bands (K+1) 2 X}
  {P : ℕ → ℕ → Prop} {s : State W L}

def Ready (s : State W L) (x : ℕ) (q : Key (K+1) X) (fence : X) : Prop :=
  ∃ y, (s.H y).op = .external x ∧ (s.H y).ty = .external x ∧
    fence < s.p y ∧ W.R 1 q (s.p y) s.endpt

theorem Ready.ask {x : ℕ} {q : Key (K+1) X} {fence : X} (r : Ready s x q fence) :
    Question s x := by
  obtain ⟨y,op,ty,_,edge⟩ := r
  exact ⟨⟨y,op,ty,1,q,edge⟩,⟨⟨y,1,q,edge⟩,Nat.zero_lt_one⟩⟩

/-- Keep the new high-priced edge at the endpoint, with a separate
low-priced copy of the permission inside the ticket. -/
theorem renew (strong : Strong W) (c : s.Control) (fence : X)
    (lo : fence < s.p c.atSlot) (x : ℕ) (key : Key (K+1) X)
    (cheap : Earlier 1 key c.band c.key) (legal : Fits key fence) :
    ∃ w, Issue s x w ∧ Ready w x key fence := by
  obtain ⟨g,a⟩ := reflect s.ok.mono s.bd c.edge
  let p := Fin.cons (α := fun _ => X) fence g
  have small (z) : p z < s.p c.atSlot := by
    cases z using Fin.cases with
    | zero => exact lo
    | succ z => simpa only [p,Fin.cons_succ] using a.below z
  obtain ⟨e,v,D⟩ := Allocation.allocate_after strong c.edge small cheap legal.1
    (fun i y h => (legal.2 i y h).trans_lt lo) 1
  let y := v 0
  let u : Template (K+1) s.n := fun _ => none
  have edge : W.R 0 (eval u g) e y :=
    strong.1 (D.bodies 0) (.inl Nat.zero_lt_one) (high_fits _)
  have result : W.R 0 (eval u g) y (s.p c.atSlot) :=
    strong.1 (D.result 0) (.inl Nat.zero_lt_one) (high_fits _)
  have prior (z) : g z < e := by simpa only [p,Fin.cons_succ] using D.prior z.succ
  let cell := token (K+1) L s.n x
  have ok := valid_capture (a := cell) (s.ok.move a) prior edge
    (by simp [Available,cell,token])
  let last := Fin.last (s.n+1)
  have final : addresses g e y last = y := last_addr _ _
  have bd (z) : addresses g e y z < s.p c.atSlot :=
    (ok.mono.monotone (Fin.le_last z)).trans_lt (final.trans_lt (W.valid result).2.2)
  let w : State W L := ⟨_,_,_,_,ok,bd⟩
  let i := (Fin.last s.n).castSucc
  let q := relabel (relabel u Fin.castSucc) Fin.castSucc
  have values : (w.H last).op = .external x ∧ (w.H last).ty = .external x ∧
      (w.H i).op = .reserve ∧ (⟨i,0,q⟩ : Link (K+1) (Fin w.n)) ∈ (w.H last).env := by
    dsimp only [w,last,i,install]
    simp only [Append.old,Append.last]
    exact ⟨rfl,rfl,rfl,List.mem_cons_self⟩
  have addr : w.p last = y := final
  refine ⟨w,⟨s.bd c.atSlot,?_,?_⟩,?_⟩
  · ext z
    change (∃ i, (install s.H cell 0 u i).op = .external z) ↔
      z = x ∨ ∃ i, (s.H i).op = .external z
    rw [install_answers,or_comm]
    simp [cell,token,eq_comm]
  · refine ⟨last,i,0,q,values.1,values.2.1,values.2.2.1,values.2.2.2,
      w.ok.links _ _ values.2.2.2,?_⟩
    have ev : eval q w.p = eval u g := by
      change eval q (addresses g e y) = _
      unfold addresses q
      rw [eval_relabel_of_labels _ _ _ _ (old_addr (extend g e) y),
        eval_relabel_of_labels _ _ _ _ (old_addr g e)]
    rw [ev,addr]
    exact result
  · refine ⟨last,values.1,values.2.1,?_⟩
    rw [addr]
    have low : fence < e := D.prior 0
    exact ⟨low.trans (W.valid edge).2.2,D.result 0⟩

/-- Produce a program on an arbitrary strong table from a compatible
system of monotone keys below a fixed separator. -/
def fromKeys (strong : Strong W) (L : ℕ) (fence : X) (below : fence < W.p)
    (key : ℕ → Key (K+1) X) (fits : ∀ x, Fits (key x) fence)
    (bounded : ∀ x, key x < high _ X) (inc : ∀ {y x}, P y x → key y < key x) :
    Program W L P where
  live s := ∃ x, Ready s x (key x) fence
  entry x := by
    let c : Control (blank W L) :=
      ⟨(0 : Fin 1),1,high _ X,W.initial 1 (by decide)⟩
    obtain ⟨s,h,r⟩ := renew strong c fence below x (key x) (.inr ⟨rfl,bounded x⟩) (fits x)
    exact ⟨s,h,x,r⟩
  dispatch s h := by
    obtain ⟨x,r⟩ := h
    refine .inr ⟨x,r.ask,?_⟩
    obtain ⟨y,_,_,above,edge⟩ := r
    intro z l
    let c : Control s := ⟨y,1,key x,edge⟩
    obtain ⟨t,a,u⟩ := renew strong c fence above z (key z) (.inr ⟨rfl,inc l⟩) (fits z)
    exact ⟨t,a,z,u⟩

def natSums : Uniform.Accum ℕ :=
  ⟨0,(· + ·),Nat.le_add_right,fun a _ _ h => Nat.add_lt_add_left h a⟩

/-- Example compiler for an arbitrary finite number of numeric coordinates.
The actual chosen digits need not be monotone or bounded. -/
theorem digits (rank : ℕ → Fin (K+1) → ℕ)
    (dec : ∀ {y x}, P y x → toLex (rank y) < toLex (rank x)) :
    Translates (K+1) P := by
  refine ⟨0,0,?_⟩
  intro X o wf W strong
  obtain ⟨F⟩ := frame W 0
  let label (n : ℕ) := F.anchor (toLex (.inl n))
  have mono : StrictMono label := fun _ _ l => F.mono (Sum.Lex.inl l)
  have bd (n : ℕ) : label n < F.sep := F.below _
  let key (x : ℕ) : Key (K+1) X :=
    toLex fun i => ↑(label (natSums.sums (rank x) i))
  refine ⟨fromKeys strong 0 F.sep F.small key ?_ ?_ ?_⟩
  · intro x
    refine ⟨fun i j l => WithTop.coe_le_coe.mpr
      (mono.monotone (natSums.legal _ l)),?_⟩
    intro i y eq
    exact (WithTop.coe_injective eq).symm.trans_le (bd _).le
  · intro x
    exact ⟨0,fun j l => (Fin.not_lt_zero j l).elim,WithTop.coe_lt_top _⟩
  · intro y x l
    obtain ⟨i,pre,lt⟩ := natSums.inc (dec l)
    refine ⟨i,?_,WithTop.coe_lt_coe.mpr (mono lt)⟩
    intro j hj
    exact congrArg (fun n => (label n : WithTop X)) (pre j hj)

theorem natural : Translates 1 ((· < ·) : ℕ → ℕ → Prop) :=
  digits (fun x _ => x) (fun l => ⟨0,fun i hi => (Fin.not_lt_zero i hi).elim,l⟩)

#print axioms renew
#print axioms fromKeys
#print axioms digits
#print axioms natural
end OmegaY.PTO.Gap.Heap.State
