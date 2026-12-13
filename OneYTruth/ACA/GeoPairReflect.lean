import OneYTruth.ACA.GeoPairClause

/-! A single coded request lists every true internal and admissible
endpoint fact on the given tuple. Its existence uses only the finite
layer bound and finite reflection of a pair. -/
namespace OneY.PairPTO.ACA.PairClause
open OneY.RootIndexed Sparse.Least
open scoped Classical

def Sorted (L : Nat → Nat → Prop) (n f : Nat) : Prop :=
  ∀ i j, i < j → j < n → L (entry f i) (entry f j)

def Bound (L : Nat → Nat → Prop) (n f b : Nat) : Prop :=
  ∀ i, i < n → L (entry f i) b

def Keep (R : Nat → Nat → Nat → Nat → Prop) (n f g : Nat) : Prop :=
  ∀ k i x y, i ≤ x → x < y → y < n →
    R k (entry f i) (entry f x) (entry f y) →
    R k (entry g i) (entry g x) (entry g y)

def Endpoint (L : Nat → Nat → Prop) (R : Nat → Nat → Nat → Nat → Prop)
    (n c K θ β f z g : Nat) : Prop :=
  ∀ k i x, i ≤ x → x < n →
    (k < K ∨ (k = K ∧ i < c ∧ L (entry f i) θ)) →
    R k (entry f i) (entry f x) β →
    R k (entry g i) (entry g x) z

def ReflectAll (L : Nat → Nat → Prop) (R : Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ n c K θ β f z, c < n → entry f c = z → Sorted L n f → Bound L n f β → R K θ z β →
    ∃ g, Sorted L n g ∧ (∀ i, i < c → entry g i = entry f i) ∧ Bound L n g z ∧
      Keep R n f g ∧ Endpoint L R n c K θ β f z g

private def facts (r n : Nat) : List Atom :=
  (List.range r).flatMap fun k => (List.range n).flatMap fun i =>
    (List.range n).flatMap fun x => (List.range n).map fun y => ⟨k,i,x,y⟩

private def templates (r n : Nat) : List TopAtom :=
  (List.range r).flatMap fun k => (List.range n).flatMap fun i =>
    (List.range n).map fun x => ⟨k,i,x⟩

private theorem mem_facts {r n k i x y : Nat} (a : k < r) (b : i ≤ x) (d : x < y) (e : y < n) :
    (⟨k,i,x,y⟩ : Atom) ∈ facts r n := by
  simp [facts,List.mem_flatMap,List.mem_map]
  exact ⟨a,by omega,by omega,e⟩

private theorem mem_templates {r n k i x : Nat} (a : k < r) (b : i ≤ x) (d : x < n) :
    (⟨k,i,x⟩ : TopAtom) ∈ templates r n := by
  simp [templates,List.mem_flatMap,List.mem_map]
  exact ⟨a,by omega,d⟩

theorem reflect_all {r : Nat} {L : Nat → Nat → Prop} (W : Pair r L) :
    ReflectAll L W.rel := by
  intro n c K θ β f z hc hz order bound control
  subst z
  let A := (facts r n).filter fun d => decide (d.Valid n ∧ d.Holds W.rel (entry f))
  let B := (templates r n).filter fun d =>
    decide (d.Valid n ∧ Admissible L K c θ (entry f) d ∧ d.Holds W.rel (entry f) β)
  have a : ∀ d ∈ A, d.Valid n ∧ d.Holds W.rel (entry f) :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have b : ∀ d ∈ B, d.Valid n ∧ Admissible L K c θ (entry f) d ∧ d.Holds W.rel (entry f) β :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  let D : Diagram := ⟨n,A,fun d h => (a d h).1⟩
  have rep : Representation L (fun _ => True) W.rel D (entry f) :=
    ⟨fun _ _ => trivial,order,fun d h => (a d h).2⟩
  obtain ⟨g,hg,fix,low,top⟩ := W.reflect D c K θ β (entry f) B hc rep trivial
    bound control (fun d h => (b d h).1) (fun d h => (b d h).2.1) (fun d h => (b d h).2.2)
  refine ⟨pack g n,?_,?_,?_,?_,?_⟩
  · intro i j ij jn
    rw [entry_pack g (Nat.lt_trans ij jn),entry_pack g jn]
    exact hg.ordered i j ij jn
  · intro i ic
    rw [entry_pack g (Nat.lt_trans ic hc)]
    exact fix i ic
  · intro i hin
    rw [entry_pack g hin]
    exact low i hin
  · intro k i x y ix xy yn pos
    have xn := Nat.lt_trans xy yn
    rw [entry_pack g (Nat.lt_of_le_of_lt ix xn),entry_pack g xn,entry_pack g yn]
    exact hg.relations ⟨k,i,x,y⟩ (List.mem_filter.mpr
      ⟨mem_facts (W.shape pos).1 ix xy yn,decide_eq_true ⟨⟨ix,xy,yn⟩,pos⟩⟩)
  · intro k i x ix xn adm pos
    rw [entry_pack g (Nat.lt_of_le_of_lt ix xn),entry_pack g xn]
    exact top ⟨k,i,x⟩ (List.mem_filter.mpr
      ⟨mem_templates (W.shape pos).1 ix xn,decide_eq_true ⟨⟨ix,xn⟩,adm,pos⟩⟩)

end OneY.PairPTO.ACA.PairClause
