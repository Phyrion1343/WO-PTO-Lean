import OneYTruth.PairPTO.Arithmetic
import OneYTruth.PairPTO.GeometricBranch

/-!
# Geometric WO in an arithmetically closed family of sets

Code a path by its initial width followed by its script choices. A
descending sequence makes every coordinate of these lists eventually
constant. The graph of the limiting function uses only number quantifiers
relative to the given sequence. Conversely, the sequence of codes of
the initial segments of a branch is arithmetical in that branch.
No ordinal comparison is needed for either direction.
-/
namespace OneY.PairPTO.Ideal

variable {M : Ideal}

private theorem tab_eq (f : Nat → Nat) (k : Nat) (l : List Nat) :
    k = l.length ∧ (∀ i, i < k → f i = l.getD i 0) ↔ (List.range k).map f = l := by
  constructor
  · rintro ⟨len,h⟩
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    have p := h i (by omega)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] at p
    simpa using p
  · rintro rfl
    refine ⟨by simp,?_⟩
    intro i hi
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
      Option.map_some,Option.getD_some]

theorem Fun.range_map {f : Nat → Nat} (hf : M.Fun f) :
    M.Fun (fun k => (List.range k).map f) := by
  have len : M.Has (fun z : Nat × List Nat => z.1 = z.2.length) :=
    M.pr (Primrec.eq.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
  have below : M.Has (fun z : (Nat × List Nat) × Nat => z.2 < z.1.1) :=
    M.pr (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  have value : M.Has (fun z : (Nat × List Nat) × Nat => f z.2 = z.1.2.getD z.2 0) := by
    unfold Fun at hf
    exact hf.comp (Primrec.snd.pair
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have each := M.all_nat (P := fun z : Nat × List Nat => fun i => i < z.1 →
    f i = z.2.getD i 0) (below.imp value)
  exact (len.and each).of_eq fun z => tab_eq f z.1 z.2

/-- Eventual coordinate values are chosen externally only after proving
that the associated graph is definable by an arithmetical formula. -/
private theorem value_iff {g : Nat → List Nat} {f : Nat → Nat}
    (h : ∀ k, ∃ N, ∀ j ≥ N, ∃ q, g j = (List.range k).map f ++ q) (k i : Nat) :
    (∃ N, ∀ j, N ≤ j → (g j).getD k 0 = i) ↔ f k = i := by
  have e : ∃ N, ∀ j, N ≤ j → (g j).getD k 0 = f k := by
    obtain ⟨N,u⟩ := h (k+1)
    refine ⟨N,fun j hj => ?_⟩
    obtain ⟨q,v⟩ := u j hj
    rw [v,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp)]
    simp only [List.getElem?_map,List.getElem?_range (Nat.lt_succ_self _),
      Option.map_some,Option.getD_some]
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨T,hT⟩ := e
    exact (hT _ (Nat.le_max_left T N)).symm.trans (hN _ (Nat.le_max_right T N))
  · rintro rfl
    exact e

theorem Fun.stable_limit {g : Nat → List Nat} {f : Nat → Nat}
    (hg : M.Fun g)
    (h : ∀ k, ∃ N, ∀ j ≥ N, ∃ q, g j = (List.range k).map f ++ q) : M.Fun f := by
  let A := ((Nat × Nat) × Nat) × Nat
  have arg : M.Fun (fun z : A => (g z.2,z.1.1.1)) :=
    (hg.precomp Primrec.snd).pair (M.prfun (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have test : M.Fun (fun z : A => (g z.2).getD z.1.1.1 0) :=
    arg.postcomp (Primrec.list_getD 0)
  have val : M.Has (fun z : A => (g z.2).getD z.1.1.1 0 = z.1.1.2) := by
    unfold Fun at test
    exact test.comp (Primrec.id.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have le : M.Has (fun z : A => z.1.2 ≤ z.2) :=
    M.pr (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have every := M.all_nat (P := fun z : (Nat × Nat) × Nat => fun j =>
    z.2 ≤ j → (g j).getD z.1.1 0 = z.1.2) (le.imp val)
  have eventually := M.ex_nat (P := fun z : Nat × Nat => fun N => ∀ j,
    N ≤ j → (g j).getD z.1 0 = z.2) every
  exact eventually.of_eq (fun z => value_iff h z.1 z.2)

open KB

private theorem pack_read {X : Type} {R : X → X → Prop} {B : KB.Branching R}
    {start : Nat → X} (hp : PrimrecPred (B.legal start)) :
    Primrec (fun i => (B.read start i).1 :: (B.read start i).2) := by
  have v : PrimrecRel (fun _ : Nat => B.legal start) := hp.comp Primrec.snd
  have t := Code.primrec_unpack v Primrec.id
  exact Primrec.list_cons.comp (Primrec.fst.comp t) (Primrec.snd.comp t)

private theorem cancel (p : List Nat) (i : Nat) : Before (p ++ [i]) p := by
  induction p with
  | nil => exact trivial
  | cons x p ih => exact .inr ⟨rfl, ih⟩

/-- The KB construction respects arithmetic closure in both directions.
The underlying states may have arbitrary cardinality. Primitive recursive
recognition of legal finite paths is sufficient. -/
theorem kb_iff (M : Ideal) {X : Type} {R : X → X → Prop}
    (B : KB.Branching R) (start : Nat → X) (hp : PrimrecPred (B.legal start)) :
    M.WO (B.lt start) ↔ ¬ ∃ n f, M.Fun f ∧ B.Branch (start n) f := by
  apply not_congr
  constructor
  · rintro ⟨g,hg,desc⟩
    let u (j : Nat) := (B.read start (g j)).1 :: (B.read start (g j)).2
    have hu : M.Fun u := hg.postcomp (pack_read hp)
    have d : ∀ j, Before (u (j+1)) (u j) := fun j => desc j
    obtain ⟨f,hf⟩ := stabilize d
    refine ⟨f 0,fun k => f (k+1),(hu.stable_limit hf).precomp Primrec.succ,?_⟩
    intro k
    obtain ⟨N,hN⟩ := hf (k+1)
    obtain ⟨q,hq⟩ := hN N le_rfl
    simp only [u,List.range_succ_eq_map,List.map_cons,List.map_map,List.cons_append,
      List.cons.injEq] at hq
    apply B.valid_prefix (q := q)
    rw [← hq.1]
    change B.valid _ ((List.range k).map (f ∘ Nat.succ) ++ q)
    rw [← hq.2]
    exact B.legal_read start (g N)
  · rintro ⟨n,f,hf,b⟩
    let p (k : Nat) : B.Node (start n) := ⟨_,b k⟩
    have v : PrimrecRel (fun _ : List Nat => B.legal start) := hp.comp Primrec.snd
    have store : Primrec (fun l : List Nat => Code.pack (B.legal start) (n,l)) :=
      Code.primrec_pack v ((Primrec.const n).pair Primrec.id)
    refine ⟨fun k => B.write start n (p k),hf.range_map.postcomp store,?_⟩
    intro k
    apply (B.lt_write start n (p (k+1)) (p k)).mpr
    change Before ((List.range (k+1)).map f) ((List.range k).map f)
    rw [List.range_succ,List.map_append,List.map_singleton]
    exact cancel _ _

theorem geom_iff (M : Ideal) (s : Nat) :
    M.WO (geomComparator s) ↔ ¬ ∃ n f, M.Fun f ∧
      ∀ k, (Scripts.branch s).valid (start n) ((List.range k).map f) :=
  M.kb_iff (Scripts.branch s) start
    (Scripts.primrec_valid_comp (Primrec.const s) Primrec.fst Primrec.snd)

end OneY.PairPTO.Ideal

#print axioms OneY.PairPTO.Ideal.geom_iff
