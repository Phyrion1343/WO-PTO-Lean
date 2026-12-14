import OneYTruth.Gap.DiagramPrice

/-!
# One bounded reading for inner and endpoint entries

A numerical address is read by the old lookup graphs. From the graph
of the input tuple we recover all ordinary digits and the left endpoint.
An index equal to the width denotes top in the key and the cut in the
right endpoint. Only the latter case tests the price.
-/
namespace OmegaY.PTO.Gap.Thin.DiagramCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U : Type} {V : ℕ → U → U → Prop} {k r : ℕ}
    {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

/-- Read position m of the numerical address at slot 0 and use it as
an index into the tuple graph. The marker denotes the object at slot b. -/
def atSlot (m t b : ℕ) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  ∃ d, Mem V d (σ 1) ∧ Graph.Entry V (σ (sl m+3)) (σ 0) d ∧
    ((d = σ 17 ∧ σ t = σ b) ∨ Graph.Entry V (σ 18) d (σ t))

theorem atSlot_small (m t b : ℕ) (c : 8 ≤ t) (a : t ≠ 26) (d : 8 ≤ b) (e : b ≠ 26) :
    RowMatrix.Small V (atSlot m t b V) := by
  have f := Small.entry (V := V) (i := sl m + 3) (j := 0) (k := 26)
    (.inr (by unfold sl; omega)) (.inl rfl) (.inr (by decide))
  have g := Small.entry (V := V) (i := 18) (j := 26) (k := t)
    (.inr (by decide)) (.inr (by decide)) (.inr c)
  have h := (Small.eq (V := V) (i := 26) (j := 17) (by decide) (by decide)).and
    (Small.eq (i := t) (j := b) (by omega) (by omega))
  apply (Small.ex (i := 26) (j := 1) (by decide) (by decide) (by decide)
    (f.and (h.or g))).congr
  simp (disch := omega) only [atSlot,sl,update_self,update_of_ne,implies_true]

def Cut (k : ℕ) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  Graph.Entry V (σ (sl (k+1)+3)) (σ 0) (σ 17)

def Band (k j : ℕ) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  Graph.Entry V (σ (sl (k+2)+3)) (σ 0) (σ (sl j))

def accept (p : Profile k r (Axis H)) (j : Fin r) (σ : ℕ → U) :=
  Band k j.val V σ ∧ (¬Cut k V σ ∨ earlier j p V σ) ∧
    ∃ u, Mem V u (σ 16) ∧ ∃ v, Mem V v (σ 16) ∧
      atSlot k 20 16 V (update (update σ 20 u) 21 v) ∧
      atSlot (k+1) 21 22 V (update (update σ 20 u) 21 v) ∧
      RowMatrix.Row k j.val 20 21 V (update (update σ 20 u) 21 v)

theorem accept_small (p : Profile k r (Axis H)) (j : Fin r) :
    RowMatrix.Small V (accept p j) := by
  have h (m) : Delta.Clean (sl m+3) := .inr (by unfold sl; omega)
  have l : RowMatrix.Small V (Cut k V) := Small.entry (h _) (.inl rfl) (.inr (by decide))
  have t : RowMatrix.Small V (Band k j.val V) :=
    Small.entry (h _) (.inl rfl) (.inr (by unfold sl; omega))
  have b := (atSlot_small (V := V) k 20 16 (by decide) (by decide) (by decide) (by decide)).and
    ((atSlot_small (k+1) 21 22 (by decide) (by decide) (by decide) (by decide)).and
      (row_small k j.val 20 21 (by decide) (by decide)))
  have d := Small.ex (i := 21) (j := 16) (by decide) (by decide) (by decide) b
  apply (t.and ((l.neg.or (earlier_small j p)).and (Small.ex (i := 20) (j := 16)
    (by decide) (by decide) (by decide) d))).congr
  simp (disch := decide) only [accept,update_of_ne,implies_true]

def hits (p : Profile k r (Axis H)) (σ : ℕ → U) :=
  ∃ τ, Vary (digits k) σ τ V ∧ (∀ i : Fin k, atSlot i.val (var i) 16 V τ) ∧
    ∃ j, accept p j τ

theorem hits_small (p : Profile k r (Axis H)) : RowMatrix.Small V (hits p) := by
  have d := Small.all fun i : Fin k => atSlot_small (V := V) i.val (var i) 16
    (by unfold var sl; omega) (by unfold var sl; omega) (by decide) (by decide)
  exact (d.and (Small.any (accept_small p))).vary (digits k) RowMatrix.high

variable [LinearOrder (Num V)] {n : Num V} {f : Tuple n (Axis H)}
    {g x : U} {b : Axis H}

def pt (f : Tuple n (Axis H)) (b : Axis H) (v : Option (Ix n)) : Axis H :=
  match v with
  | none => b
  | some j => f j

structure Params (H : HeadData V) (A : Raw (Tests V)) (T : Fin r → U)
    (n : Num V) (g : U) (b : Axis H) (z : Num V) (σ : ℕ → U) : Prop where
  mat : Assigned A T σ
  address : σ 0 = z.val
  omega : σ 1 = H.omega
  height : σ 16 = H.height
  width : σ 17 = n.val
  graph : σ 18 = g
  cut : σ 22 = b.val
  lookup : ∀ m, Unary V (σ (sl m+3)) (fun y => get A y m)

variable {σ τ : ℕ → U} {z : Num V}

omit [LinearOrder (Num V)] in
theorem Params.vary (c : Params H A T n g b z σ) (v : Vary (digits k) σ τ V) :
    Params H A T n g b z τ :=
  ⟨c.mat.vary v,(v.low _ (by decide)).trans c.address,(v.low _ (by decide)).trans c.omega,
    (v.low _ (by decide)).trans c.height,(v.low _ (by decide)).trans c.width,
    (v.low _ (by decide)).trans c.graph,(v.low _ (by decide)).trans c.cut,
    fun m => by rw [v.other _ 3 (.inr rfl)]; exact c.lookup m⟩

omit [LinearOrder (Num V)] in
theorem Params.up (c : Params H A T n g b z σ) (i : ℕ) (w : U) (e : i = 20 ∨ i = 21) :
    Params H A T n g b z (update σ i w) := by
  refine ⟨c.mat.up (by omega) _,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | simp (disch := omega) only [update_of_ne,c.address,c.omega,c.height,c.width,c.graph,c.cut])
  intro m
  rw [update_of_ne (by unfold sl; omega)]
  exact c.lookup m

variable (dom : Graph.OnDomain V g n.val) (graph : ∀ i : Ix n, Graph.Entry V g i.val.val (f i).val)

include dom graph in
theorem atSlot_iff (c : Params H A T n g b z σ)
    (i t a₀ : ℕ) (w : Axis H) (a₁ : σ a₀ = w.val)
    (v : Option (Ix n)) (a₂ : get A z i = index n v) :
    atSlot i t a₀ V σ ↔ σ t = (pt f w v).val := by
  have read (d : U) (m : Mem V d H.omega) :
      Graph.Entry V (σ (sl i+3)) z.val d ↔ d = (get A z i).val :=
    (c.lookup i z ⟨d,(H.numbers d).mpr m⟩).trans Subtype.val_inj.symm
  rw [atSlot,c.omega,c.address,c.width,c.graph,a₁]
  have h : (∃ d, Mem V d H.omega ∧ Graph.Entry V (σ (sl i+3)) z.val d ∧
      ((d = n.val ∧ σ t = w.val) ∨ Graph.Entry V g d (σ t))) ↔
      (((index n v).val = n.val ∧ σ t = w.val) ∨ Graph.Entry V g (index n v).val (σ t)) := by
    rw [← a₂]
    constructor
    · rintro ⟨d,m,l,s⟩
      obtain rfl := (read d m).mp l
      exact s
    exact fun s => ⟨_,(H.numbers _).mp (get A z i).property,(c.lookup i _ _).mpr rfl,s⟩
  refine h.trans ?_
  cases v with
  | none =>
    have e : ¬Graph.Entry V g n.val (σ t) :=
      fun l => irreflexive H n.val (dom.domain l)
    simp [index,e,pt]
  | some j =>
    have ne : j.val.val ≠ n.val := fun e => j.property.ne (Subtype.ext e)
    simp only [index,pt,ne,false_and,false_or]
    exact ⟨fun l => dom.single l (graph j),fun eq => eq.symm ▸ graph j⟩

#print axioms hits_small
#print axioms atSlot_iff
end OmegaY.PTO.Gap.Thin.DiagramCode
