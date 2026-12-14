import OneYTruth.Gap.Append
import OneYTruth.Gap.Challenge

/-!
# Realising the ticket interface on finite heaps

Opening an execution and answering a challenge both install an actual
ticket. A challenge may use any previously installed ticket. The local
control invariant of the object program remains a separate obligation.
-/
namespace OmegaY.PTO.Gap.Heap
open OmegaY.Keys OmegaY.PTO.Gap.Heap.Append
variable {K L r : ℕ} {X : Type} [LinearOrder X] {W : Bands K r X}

structure State (W : Bands K r X) (L : ℕ) where
  n : ℕ
  H : Store K L n
  p : Fin n → X
  endpt : X
  ok : Valid W H p
  bd : ∀ z, p z < endpt

namespace State
variable {s s' : State W L}

def tickets (s : State W L) : Set ℕ :=
  {x | ∃ z, (s.H z).op = .external x}

/-- An actual edge. A template for the *next* price is needed for the
link from the new closure to its reserve. It may be decided after copying. -/
structure Control (s : State W L) where
  atSlot : Fin s.n
  band : ℕ
  key : Key K X
  edge : W.R band key (s.p atSlot) s.endpt

structure Issue (s : State W L) (x : ℕ) (t : State W L) : Prop where
  lower : t.endpt < s.endpt
  exactSet : t.tickets = insert x s.tickets
  held : ∃ y e j q,
    (t.H y).op = .external x ∧ (t.H y).ty = .external x ∧
    (t.H e).op = .reserve ∧ (⟨e,j,q⟩ : Link K (Fin t.n)) ∈ (t.H y).env ∧
    W.R j (eval q t.p) (t.p e) (t.p y) ∧ W.R j (eval q t.p) (t.p y) t.endpt

def token (K L n x : ℕ) : Cell K L (Fin n) :=
  ⟨.external x,[x],.external x,[],[],[]⟩

theorem issue (strong : Strong W) (c : Control s) (x : ℕ)
    {g : Fin s.n → X} (a : Reflected W s.p g c.atSlot c.band c.key s.endpt)
    {j : ℕ} {t : Template K s.n} (low : Earlier j (eval t g) c.band c.key)
    (legal : Monotone (fun k => eval t g k)) :
    ∃ w, Issue s x w ∧ w.endpt = s.p c.atSlot := by
  let y := token K L s.n x
  obtain ⟨e,b,ok,bd,link,used,_⟩ :=
    Append.allocate (a := y) strong s.ok c.edge a low legal
      (by simp [y,token]) (by simp [Available,y,token])
  let w : State W L := ⟨_,_,_,_,ok,bd⟩
  refine ⟨w,⟨s.bd c.atSlot,?_,?_⟩,rfl⟩
  · ext z
    change (∃ i, (install s.H y j t i).op = .external z) ↔
      z = x ∨ ∃ i, (s.H i).op = .external z
    rw [install_answers,or_comm]
    simp [y,token,eq_comm]
  · let i := (Fin.last s.n).castSucc
    let u := Fin.last (s.n+1)
    let q := relabel (relabel t Fin.castSucc) Fin.castSucc
    have entry : (w.H u).op = .external x ∧ (w.H u).ty = .external x ∧
        (w.H i).op = .reserve ∧ (⟨i,j,q⟩ : Link K (Fin w.n)) ∈ (w.H u).env := by
      dsimp only [w,u,i,install]
      simp only [Append.old,Append.last]
      exact ⟨rfl,rfl,rfl,List.mem_cons_self⟩
    refine ⟨u,i,j,q,entry.1,entry.2.1,entry.2.2.1,entry.2.2.2,
      w.ok.links u _ entry.2.2.2,?_⟩
    have ev : eval q w.p = eval t g := by
      change eval q (addresses g e b) = _
      unfold addresses
      unfold q
      rw [eval_relabel_of_labels _ _ _ _ (old_addr (extend g e) b),
        eval_relabel_of_labels _ _ _ _ (old_addr g e)]
    rw [ev,show w.p u = b from last_addr _ _]
    exact used

/-- Finite-state entry from the top edge, with no ticket assumptions. -/
def blank (W : Bands K r X) (L : ℕ) : State W L where
  n := 1
  H := fun _ => reserve
  p := fun _ => W.p
  endpt := W.E
  ok := by
    refine ⟨fun i j l => (l.ne (Subsingleton.elim i j)).elim,
      fun _ => trivial,?_,?_,?_⟩ <;> simp [reserve]
  bd := fun _ => W.lt

theorem start {W : Bands K (r+2) X} (strong : Strong W) (L x : ℕ) :
    ∃ t, Issue (blank W L) x t ∧ t.endpt = W.p ∧ t.tickets = {x} := by
  let c : Control (blank W L) :=
    ⟨(0 : Fin 1),r+1,high K X,W.initial _ (Nat.lt_succ_self _)⟩
  obtain ⟨g,a⟩ := reflect (blank W L).ok.mono (blank W L).bd c.edge
  let t : Template K 1 := fun _ => none
  have l : Earlier r (eval t g) c.band c.key := .inl (Nat.lt_succ_self _)
  obtain ⟨s,h,endpt⟩ := issue strong c x a l (fun _ _ _ => le_rfl)
  have eq : (blank W L).tickets = ∅ := by
    ext z
    simp [tickets,blank,reserve]
  exact ⟨s,h,endpt,by simp [h.exactSet,eq]⟩

/-- Any price in a strictly lower band is affordable at reply time.
The proof works for an arbitrary input order, even an ill-founded one. -/
theorem reply (strong : Strong W) (c : Control s) (active : 0 < c.band)
    (x : ℕ) : ∃ t, Issue s x t := by
  obtain ⟨g,a⟩ := reflect s.ok.mono s.bd c.edge
  let u : Template K s.n := fun _ => none
  have l : Earlier 0 (eval u g) c.band c.key := .inl active
  obtain ⟨t,h,_⟩ := issue strong c x a l (fun _ _ _ => le_rfl)
  exact ⟨t,h⟩

end State
end OmegaY.PTO.Gap.Heap
