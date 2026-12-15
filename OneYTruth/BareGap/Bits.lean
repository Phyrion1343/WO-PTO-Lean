import OneYTruth.BareGap.Laws

/-! Coding all true atoms from bounded queries. We only require the
bit test on addresses belonging to the specified diagram. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Bits
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix DiagramCode
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {k : ℕ} {R : InternalHull.Rel k r (Axis H)}

section
variable [LinearOrder (Num V)] {n : Num V} {j j' : Fin r}
    {s t : Form k n} {x y : Ix n} {v w : Option (Ix n)}

theorem index_inj (n : Num V) : Injective (DiagramCode.index n) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (j.property.ne h.symm).elim
  · exact (i.property.ne h).elim
  exact congrArg some (Subtype.ext h)

theorem unique (h : KeyDecode.Numbers A)
    (e : addr A j s x v = addr A j' t y w) :
    j = j' ∧ s = t ∧ x = y ∧ v = w := by
  have eq (a) := congrArg (fun z => get A z a) e
  refine ⟨Fin.ext (h.numerals.injective ?_),funext fun i => index_inj n ?_,Subtype.ext ?_,index_inj n ?_⟩
  · exact (DiagramCode.band _ _ _ _ _).symm.trans ((eq (k+2)).trans (DiagramCode.band _ _ _ _ _))
  · exact (coord _ _ _ _ _ i).symm.trans ((eq i.val).trans (coord _ _ _ _ _ i))
  · exact (left _ _ _ _ _).symm.trans ((eq k).trans (left _ _ _ _ _))
  exact (right _ _ _ _ _).symm.trans ((eq (k+1)).trans (right _ _ _ _ _))

def AllAt (A : Raw (Tests V)) (D : InternalHull.Diagram k r n) (z : Num V) :=
  (∀ j t x y, addr A j t x (some y) = z → D.inner j t x y) ∧
    (∀ j t x, addr A j t x none = z → D.ends j t x)

theorem at_inner (h : KeyDecode.Numbers A) (D : InternalHull.Diagram k r n) :
    AllAt A D (addr A j s x (some y)) ↔ D.inner j s x y := by
  refine ⟨fun e => e.1 _ _ _ _ rfl,fun e => ⟨?_,?_⟩⟩
  · intro a b c d l
    obtain ⟨rfl,rfl,rfl,z⟩ := unique h l
    cases z; exact e
  intro a b c l
  cases (unique h l).2.2.2

theorem at_end (h : KeyDecode.Numbers A) (D : InternalHull.Diagram k r n) :
    AllAt A D (addr A j s x none) ↔ D.ends j s x := by
  refine ⟨fun e => e.2 _ _ _ rfl,fun e => ⟨?_,?_⟩⟩
  · intro a b c d l
    cases (unique h l).2.2.2
  intro a b c l
  obtain ⟨rfl,rfl,rfl,_⟩ := unique h l
  exact e

section
variable {s : X → Form k n} {u : X → Ix n} {v : X → Option (Ix n)} {z : X → Num V}

theorem address (P : PairGraph.Defines H A.pair) (j : Fin r)
    (l : Term Γ (fun x => (z x).val))
    (h : ∀ i, Term Γ (fun x => (DiagramCode.index n (s x i)).val))
    (ti : Term Γ (fun x => (u x).val.val))
    (ty : Term Γ (fun x => (DiagramCode.index n (v x)).val)) :
    Def V Γ (fun x => addr A j (s x) (u x) (v x) = z x) := by
  have m := Eval.op P (Eval.number H ti) (Eval.op P (Eval.number H ty)
    (Eval.constant H (A.pair (Sentence.num A j.val) A.zero)))
  have a := Eval.cons P (a := fun i x => DiagramCode.index n (s x i))
    (fun i => Eval.number H (h i)) m
  exact Eval.num_eq a (Eval.number H l)

end
end

end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Bits
