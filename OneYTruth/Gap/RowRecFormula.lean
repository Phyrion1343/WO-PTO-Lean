import OneYTruth.Gap.RowRecStorage

/-!
# Bounded checks for a candidate initial segment

Every answer to a lookup is computed from the candidate set. The
checker ranges over all internal tuples, including when the candidate
is being tested as a subcomputation of the next row.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable {s : X → Index H k r} {x : X → Axis H} {z g : X → U}

theorem pack_small {f : X → Fin k → U} (A : Raw (Tests V))
    (a : Term Γ z) (t : ∀ i, Term Γ (fun w => f w i)) :
    Def V Γ (fun w => Pack V A (z w) (f w)) :=
  (Def.finite A.zero.val (fun i => Def.entry a (Term.const (num A i.val)) (t i))).and
    (PacketTower.forall_mem a (Def.any A.zero.val (fun i =>
      PacketTower.pair (Term.snd _ _) (Term.const (num A i.val)) ((t i).fst id))))

theorem code_term (A : Raw (Tests V)) {j : Fin r} {b : X → Axis H} {d : X → Fin k → Axis H}
    (tz : Term Γ z) (tb : Term Γ (fun w => (b w).val))
    (td : ∀ i, Term Γ (fun w => (d w i).val)) (tx : Term Γ (fun w => (x w).val)) :
    Def V Γ (fun w => Code A (z w) (Index.mk (b w) j (d w)) (x w)) := by
  refine pack_small A tz (f := fun w => fields A ⟨b w,j,d w⟩ (x w)) ?_
  intro i
  unfold fields
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact Term.const _
  | cast i =>
    simp only [Fin.snoc_castSucc]
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact tb
    | cast i =>
      simp only [Fin.snoc_castSucc]
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact tx
      | cast i => simp only [Fin.snoc_castSucc]; exact td _

theorem bindMany {d : X → Fin k → Axis H}
    (p : ∀ i, Point H Γ (fun w => d w i)) {P : X → (Fin k → Axis H) → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
      ∀ t : Y → Fin k → Axis H, (∀ i, Term Δ (fun w => (t w i).val)) →
      Def V Δ (fun y => P (π y) (t y))) :
    Def V Γ (fun w => P w (d w)) := by
  obtain ⟨_,a⟩ := digit_bound H
  have all : Def V Γ (fun w => ∀ t, (∀ i, d w i = t i) → P w t) := by
    refine Def.vectors (axes H a) (fun _ (x : Axis H) => x) ?_ ?_
    · exact (Def.constProp H.height True).congr fun _ => by simp
    intro Z Θ π m t l
    exact (Def.finite H.height fun i =>
      Eval.axis_eq (m.point (p i)) (Eval.axis (l i))).imp (h π m t l)
  exact all.congr fun w => ⟨fun g => g _ (fun _ => rfl),fun g t e => funext e ▸ g⟩

theorem code_small (A : Raw (Tests V)) (tz : Term Γ z) (t : Var H Γ s) (e : Point H Γ x) :
    Def V Γ (fun w => Code A (z w) (s w) (x w)) := by
  refine t.split (P := fun w j => Code A (z w)
    (Index.mk (s w).target j (s w).digits) (x w)) ?_
  intro j
  refine bindMany (d := fun w => (s w).digits) t.digits
    (P := fun w d => Code A (z w) (Index.mk (s w).target j d) (x w)) ?_
  intro Y Δ π m d td
  exact Eval.useAxis (m.point e) (Eval.useAxis ((m.point t.target).fst Axis.val)
    (code_term A (j := j) (((m.term tz).fst Axis.val).fst Axis.val)
      (Term.snd _ Axis.val) (fun i => ((td i).fst Axis.val).fst Axis.val)
      ((Term.snd Δ Axis.val).fst Axis.val)))

def Knows (H : HeadData V) (Γ : Set (X → U)) (W : X → State H k r) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map Δ Γ π →
    ∀ {s : Y → Index H k r} {x : Y → Axis H}, Var H Δ s → Point H Δ x →
    Def V Δ (fun y => W (π y) (s y) (x y))

theorem read_small (A : Raw (Tests V)) (tg : Term Γ g) :
    Knows H Γ (fun w => read (k := k) (r := r) A (g w)) := by
  intro Y Δ π m s x t e
  have l := Map.fst Δ (id : U → U)
  exact PacketTower.exists_mem (m.term tg) (code_small A (Term.snd _ _) (t.comp l) (l.point e))

variable {W : X → State H k r}

theorem Knows.comp (d : Knows H Γ W) {π : Y → X} (m : Map Δ Γ π) : Knows H Δ (W ∘ π) :=
  fun _ l => d _ (m.trans l)

theorem Knows.oracle (d : Knows H Γ W) : Oracle H Γ (fun w => lookup (W w)) := by
  intro Y Δ π m j q b c t e p _
  exact d _ m (Var.of_key j t p) e

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem clause_small (d : Knows H Γ W) (t : Var H Γ s) (e : Point H Γ x) :
    Def V Γ (fun w => clause A (W w) (s w) (x w)) := by
  letI := numOrder H
  exact t.split (P := fun w j => x w < (s w).target ∧ PTO.Fits (key (s w)) (x w) ∧
    InternalHull.Request (DiagramCode.language H A k r) (lookup (W w))
      (InternalHull.Price j (key (s w))) (x w) (s w).target)
    (fun j => Oracle.clause (num_lt H) P D d.oracle t.target j t.keyVar e)

theorem valid_small (d : Knows H Γ W) (t : Var H Γ s) :
    Def V Γ (fun w => Valid A (W w) (s w)) := by
  refine allIndex ?_
  intro Y Δ π m i l
  refine (l.le (t.comp m)).imp (allAxis ?_)
  intro Z Θ ρ n y k
  exact (d _ (m.trans n) (l.comp n) k).iff
    (clause_small P D (d.comp (m.trans n)) (l.comp n) k)

#print axioms valid_small
end OmegaY.PTO.Gap.Thin.RowRec
