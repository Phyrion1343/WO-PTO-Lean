import OneYTruth.PairPTO.GeometricBranch

/-!
# Primitive-recursive embeddings between geometric fragments

A script legal with s layers remains legal with any larger t. At each step
the entire unbounded score function can stay unchanged because the layer
parameter occurs only in the legality test.
-/
namespace OneY.PairPTO
namespace Scripts

variable {s t : Nat} (le : s ≤ t)

include le

theorem fire_mono {q : Cmd} {z : Option State} {c : State}
    (h : fire s q z = some c) : fire t q z = some c := by
  cases z with
  | none => contradiction
  | some b =>
    simp only [fire, Option.bind_some] at h ⊢
    split at h
    · rename_i ok
      have ok' : legal t q b :=
        ⟨ok.1,ok.2.1,Nat.lt_of_lt_of_le ok.2.2.1 le,ok.2.2.2⟩
      rw [if_pos ok', h]
    · contradiction

theorem run_mono {p : List Cmd} {z : Option State} {c : State}
    (h : run s p z = some c) : run t p z = some c := by
  induction p generalizing c with
  | nil => exact h
  | cons q p ih =>
    change fire s q (run s p z) = some c at h
    change fire t q (run t p z) = some c
    cases e : run s p z with
    | none => rw [e] at h; contradiction
    | some b =>
      rw [e] at h
      rw [ih e]
      exact fire_mono le h

theorem finish_mono {i : Nat} {z : Option State} {c : State}
    (h : finish s i z = some c) : finish t i z = some c := by
  unfold finish at h ⊢
  cases d : Encodable.decode (α := Program) i with
  | none => rw [d] at h; contradiction
  | some p =>
    rw [d] at h
    simp only [Option.bind_some] at h ⊢
    cases e : run s p.1 z with
    | none => rw [e] at h; contradiction
    | some b =>
      rw [e] at h
      rw [run_mono le e]
      exact h

theorem eval_mono {p : List Nat} {z : Option State} {c : State}
    (h : eval s p z = some c) : eval t p z = some c := by
  induction p generalizing z with
  | nil => exact h
  | cons i p ih =>
    change eval s p (finish s i z) = some c at h
    change eval t p (finish t i z) = some c
    cases e : finish s i z with
    | none => rw [e,eval_none] at h; contradiction
    | some b =>
      rw [e] at h
      rw [finish_mono le e]
      exact ih h

theorem valid_mono {p : List Nat} {b : State} (h : (branch s).valid b p) :
    (branch t).valid b p := by
  rw [valid_iff] at h ⊢
  cases e : eval s p (some b) with
  | none => rw [e] at h; contradiction
  | some c => rw [eval_mono le e]; rfl

theorem rel_mono {a b : State} (h : R s a b) : R t a b := by
  obtain ⟨i,hi⟩ := round_iff.mp h
  exact round_iff.mpr ⟨i,finish_mono le hi⟩

end Scripts

open Scripts

/-- Keep the starting width and list of script codes. Only the bijection
between legal paths and natural numbers depends on the layer count. -/
noncomputable def geomLift (s t i : Nat) : Nat :=
  KB.Code.pack ((branch t).legal start) ((branch s).read start i)

theorem primrec_geomLift_comp {A : Type} [Primcodable A] {s t i : A → Nat}
    (hs : Primrec s) (ht : Primrec t) (hi : Primrec i) :
    Primrec (fun z => geomLift (s z) (t z) (i z)) := by
  have legal {u : A → Nat} (hu : Primrec u) :
      PrimrecRel (fun z => (branch (u z)).legal start) :=
    uniform_valid.comp ((hu.comp Primrec.fst).pair Primrec.snd)
  exact KB.Code.primrec_pack (legal ht) (KB.Code.primrec_unpack (legal hs) hi)

theorem uniform_geomLift :
    Primrec (fun z : Nat × Nat × Nat => geomLift z.1 z.2.1 z.2.2) :=
  primrec_geomLift_comp Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem primrec_geomLift (s t : Nat) : Primrec (geomLift s t) :=
  primrec_geomLift_comp (Primrec.const s) (Primrec.const t) Primrec.id

variable {s t : Nat} (le : s ≤ t)

include le

theorem read_geomLift (i : Nat) :
    (branch t).read start (geomLift s t i) = (branch s).read start i :=
  KB.Code.unpack_pack _ _ (valid_mono le ((branch s).legal_read start i))

theorem geomLift_injective : Function.Injective (geomLift s t) := by
  intro i j e
  apply (branch s).read_injective start
  rw [← read_geomLift le i, ← read_geomLift le j, e]

theorem geomLift_iff (i j : Nat) :
    geomComparator t (geomLift s t i) (geomLift s t j) ↔ geomComparator s i j := by
  unfold geomComparator KB.Branching.lt
  rw [read_geomLift le, read_geomLift le]

noncomputable def geomEmbedding (h : s ≤ t) : geomComparator s ↪r geomComparator t where
  toFun := geomLift s t
  inj' := geomLift_injective h
  map_rel_iff' := geomLift_iff h _ _

theorem geometric_descent_lift (g : Nat → Nat) (h : ∀ j, geomComparator s (g (j+1)) (g j)) :
    ∀ j, geomComparator t (geomLift s t (g (j+1))) (geomLift s t (g j)) :=
  fun j => (geomLift_iff le _ _).mpr (h j)

end OneY.PairPTO

#print axioms OneY.PairPTO.uniform_geomLift
#print axioms OneY.PairPTO.geomEmbedding
