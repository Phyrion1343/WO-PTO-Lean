import OneY.PairPTO.Reflection

/-!
# Restricting a reflection-pair witness to fewer layers

One reflection in the highest layer supplies a point related to the
old left seed on all lower layers. A second reflection freezes this
point and copies the old left seed below itself. A third gives room
above both new labels for a strict initial segment.
-/

namespace OneY.PairPTO.Pair

open OneY.RootIndexed

variable {X : Type} {lt : X → X → Prop} {r s : Nat}

def restrictedRel (W : Pair s lt) (r : Nat) (a : X)
    (k : Nat) (i x y : {p : X // lt p a}) : Prop :=
  k < r ∧ W.rel k i.val x.val y.val

private theorem restrict_reflect (W : Pair s lt) (tr : ∀ {a b c}, lt a b → lt b c → lt a c)
    (a : X) : FiniteReflection (fun x y : {p : X // lt p a} => lt x.val y.val)
      (fun _ => True) (W.restrictedRel r a) := by
  intro G cut k p u f needs hcut hf _ bound paid valid adm holds
  let v := fun j => (f j).val
  have rep : Representation lt (fun _ => True) W.rel G v :=
    ⟨fun _ _ => trivial, hf.ordered, fun d hd => (hf.relations d hd).2⟩
  obtain ⟨g, hg, fixed, below, templates⟩ := W.reflect G cut k p.val u.val v needs
    hcut rep trivial bound paid.2 valid adm (fun d hd => (holds d hd).2)
  let out : Nat → {p : X // lt p a} := fun j =>
    if hj : j < G.size then ⟨g j, tr (below j hj) (f cut).property⟩ else f j
  have eq : ∀ j, j < G.size → (out j).val = g j := by
    intro j hj
    unfold out
    rw [dif_pos hj]
  refine ⟨out, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j ij jn
    change lt (out i).val (out j).val
    rw [eq i (Nat.lt_trans ij jn), eq j jn]
    exact hg.ordered i j ij jn
  · intro d hd
    obtain ⟨le, lt, valid⟩ := G.valid d hd
    refine ⟨(hf.relations d hd).1, ?_⟩
    rw [eq d.root (by omega), eq d.parent (by omega), eq d.child valid]
    exact hg.relations d hd
  · intro j hj
    exact Subtype.ext ((eq j (Nat.lt_trans hj hcut)).trans (fixed j hj))
  · intro j hj
    change lt (out j).val (f cut).val
    rw [eq j hj]
    exact below j hj
  · intro d hd
    obtain ⟨le, vn⟩ := valid d hd
    refine ⟨(holds d hd).1, ?_⟩
    rw [eq d.root (by omega), eq d.parent vn]
    exact templates d hd

/-- A lower-language seed lying wholly inside an initial segment
suffices to restrict the entire reflection interface to that segment. -/
def below (W : Pair s lt) (tr : ∀ {a b c}, lt a b → lt b c → lt a c)
    {a y z : X} (yz : lt y z) (za : lt z a) (init : ∀ i, i < r → W.rel i y y z) :
    Pair r (fun x y : {x : X // lt x a} => lt x.val y.val) where
  left := ⟨y, tr yz za⟩
  right := ⟨z, za⟩
  ordered := yz
  rel := W.restrictedRel r a
  shape := by
    intro k p x y h
    obtain ⟨_, root, parent⟩ := W.shape h.2
    exact ⟨h.1, root.imp_left Subtype.ext, parent⟩
  weaken := fun lt h => ⟨h.1, W.weaken lt h.2⟩
  initial := fun i hi => ⟨hi, init i hi⟩
  reflect := W.restrict_reflect tr a

variable (W : Pair (r+1) lt)

theorem lower_seed :
    ∃ y, lt y W.left ∧ ∀ i, i < r → W.rel i y y W.left := by
  let G : Diagram := ⟨1, [], by simp⟩
  let needs := (List.range r).map fun i => TopAtom.mk i 0 0
  have haveNeed : ∀ {d}, d ∈ needs → ∃ i, i < r ∧ d = TopAtom.mk i 0 0 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  have rep : Representation lt (fun _ => True) W.rel G (fun _ => W.left) := by
    refine ⟨fun _ _ => trivial, ?_, by simp [G]⟩
    intro i j ij jn
    change j < 1 at jn
    omega
  obtain ⟨g, _, _, bound, result⟩ := W.reflect G 0 r W.left W.right (fun _ => W.left)
    needs (Nat.zero_lt_succ _) rep trivial (fun _ _ => W.ordered)
    (W.initial r (Nat.lt_succ_self _))
    (by intro d hd; obtain ⟨_, _, rfl⟩ := haveNeed hd; exact ⟨Nat.le_refl _, Nat.zero_lt_succ _⟩)
    (by intro d hd; obtain ⟨_, hi, rfl⟩ := haveNeed hd; exact .inl hi)
    (by intro d hd; obtain ⟨i, hi, rfl⟩ := haveNeed hd; exact W.initial i (Nat.lt_succ_of_lt hi))
  refine ⟨g 0, bound 0 (Nat.zero_lt_succ _), ?_⟩
  intro i hi
  exact result ⟨i,0,0⟩ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- One reflection with the first point fixed, copying a finite family
of edges to the second point. An empty family yields a plain intermediate point. -/
theorem copy_above (tr : ∀ {a b c}, lt a b → lt b c → lt a c)
    {y : X} (hy : lt y W.left) (h : ∀ i, i < s → W.rel i y y W.left) :
    ∃ z, lt y z ∧ lt z W.left ∧ ∀ i, i < s → W.rel i y y z := by
  let atoms := (List.range s).map fun i => Atom.mk i 0 0 1
  have haveAtom : ∀ {d}, d ∈ atoms → ∃ i, i < s ∧ d = Atom.mk i 0 0 1 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  let G : Diagram := ⟨2, atoms, by
    intro d hd
    obtain ⟨_, _, rfl⟩ := haveAtom hd
    exact ⟨Nat.le_refl _, Nat.zero_lt_succ _, Nat.lt_succ_self _⟩⟩
  let f : Nat → X := fun i => if i = 0 then y else W.left
  have rep : Representation lt (fun _ => True) W.rel G f := by
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · intro i j ij jn
      change j < 2 at jn
      rw [show i = 0 by omega, show j = 1 by omega]
      exact hy
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := haveAtom hd
      exact h i hi
  have bound : Bounded lt G.size f W.right := by
    intro i _
    unfold f
    split
    · exact tr hy W.ordered
    · exact W.ordered
  obtain ⟨g, hg, fixed, below, _⟩ := W.reflect G 1 r W.left W.right f []
    (Nat.lt_succ_self _) rep trivial bound (W.initial r (Nat.lt_succ_self _))
    (by simp) (by simp) (by simp)
  have gy : g 0 = y := fixed 0 (Nat.zero_lt_succ _)
  refine ⟨g 1, gy ▸ hg.ordered 0 1 (Nat.zero_lt_succ _) (Nat.lt_succ_self _),
    below 1 (Nat.lt_succ_self _), ?_⟩
  intro i hi
  rw [← gy]
  exact hg.relations ⟨i,0,0,1⟩ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem restriction (tr : ∀ {a b c}, lt a b → lt b c → lt a c) :
    ∃ a, lt a W.left ∧ Nonempty (Pair r (fun x y : {x : X // lt x a} => lt x.val y.val)) := by
  obtain ⟨y, hy, low⟩ := W.lower_seed
  obtain ⟨z, yz, hz, init⟩ := W.copy_above tr hy low
  obtain ⟨a, za, ha, _⟩ := W.copy_above (s := 0) tr hz
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  exact ⟨a, ha, ⟨W.below tr yz za init⟩⟩

end OneY.PairPTO.Pair
