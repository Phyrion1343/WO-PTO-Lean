import OneYTruth.PairPTO.GeomIdeal
import OneYTruth.PairPTO.GeometricEmbedding

/-!
# Arithmetic passage between script paths, finite tables and actual rounds

The graph of a run in the model consists only of its observed finite
tables. Arbitrary entries outside the visible triangles of the total
score functions have no effect. A transition of finite tables can have
many witnesses. The least matching script is arithmetically definable
from the run. Conversely, a branch determines a run by finite evaluation.
-/
namespace OneY.PairPTO.Ideal

open Scripts
variable {M : Ideal} {s t n : Nat}

/-- The smaller fragment uses the same script choices. The program on
natural codes changes by the primitive recursive translation geomLift. -/
theorem geom_down (le : s ≤ t) (h : M.WO (geomComparator t)) :
    M.WO (geomComparator s) := by
  rintro ⟨f,hf,d⟩
  exact h ⟨_,hf.postcomp (primrec_geomLift s t),geometric_descent_lift le f d⟩

private theorem least_witness {p : Nat → Nat → Prop}
    (h : M.Has (fun z : Nat × Nat => p z.1 z.2))
    (total : ∀ j, ∃ i, p j i) :
    ∃ f : Nat → Nat, M.Fun f ∧ ∀ j, p j (f j) := by
  classical
  let f j := Nat.find (total j)
  have low : M.Has (fun z : (Nat × Nat) × Nat => z.2 < z.1.2) :=
    M.pr (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  have val : M.Has (fun z : (Nat × Nat) × Nat => p z.1.1 z.2) :=
    h.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have min := M.all_nat (P := fun z : Nat × Nat => fun k => k < z.2 → ¬p z.1 k)
    (low.imp val.not)
  refine ⟨f, (h.and min).of_eq ?_, fun j => Nat.find_spec (total j)⟩
  rintro ⟨j,i⟩
  change (p j i ∧ ∀ k, k < i → ¬p j k) ↔ Nat.find (total j) = i
  constructor
  · rintro ⟨hi,e⟩
    exact Nat.le_antisymm (Nat.find_min' (total j) hi)
      (Nat.le_of_not_gt (fun lt => e _ lt (Nat.find_spec (total j))))
  · rintro rfl
    exact ⟨Nat.find_spec (total j), fun _ lt => Nat.find_min (total j) lt⟩

private theorem step_graph {g : Nat → Box} (h : M.Fun g) (s : Nat) :
    M.Has (fun z : Nat × Nat =>
      finishB s z.2 (some (g z.1)) = some (g (z.1+1))) := by
  have left : M.Fun (fun z : Nat × Nat => (z.2,g z.1)) :=
    (M.prfun Primrec.snd).pair (h.precomp Primrec.fst)
  have proc : Primrec (fun z : Nat × Box => finishB s z.1 (some z.2)) :=
    primrec_finishB (Primrec.const s) Primrec.fst (Primrec.option_some.comp Primrec.snd)
  have right : M.Fun (fun z : Nat × Nat => some (g (z.1+1))) :=
    (h.precomp (Primrec.succ.comp Primrec.fst)).postcomp Primrec.option_some
  have pair := (left.postcomp proc).pair right
  unfold Fun at pair
  exact M.ex (P := fun z : Nat × Nat => fun w : Option Box × Option Box =>
    (finishB s z.2 (some (g z.1)),some (g (z.1+1))) = w ∧ w.1 = w.2)
    (pair.and (M.pr (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))) |>.of_eq fun _ => by simp

/-- A model run of finite boxes gives a branch of executable scripts
in the same model, without choosing any extra second-order set. -/
theorem branch_of_boxes {g : Nat → Box} (h : M.Fun g)
    (h₀ : g 0 = pack s (start n))
    (step : ∀ j, ∃ i, finishB s i (some (g j)) = some (g (j+1))) :
    ∃ f : Nat → Nat, M.Fun f ∧ (branch s).Branch (start n) f := by
  obtain ⟨f,hf,run⟩ := least_witness
    (p := fun j i => finishB s i (some (g j)) = some (g (j+1))) (step_graph h s) step
  have eq (k : Nat) : evalB s ((List.range k).map f) (some (pack s (start n))) =
      some (g k) := by
    induction k with
    | zero => rw [h₀]; rfl
    | succ k ih =>
      unfold evalB at ih ⊢
      rw [List.range_succ,List.map_append,List.map_singleton,List.foldl_append,ih]
      exact run k
  refine ⟨f,hf,fun k => ?_⟩
  rw [valid_iff]
  have e := evalB_pack s ((List.range k).map f) (some (start n))
  rw [Option.map_some,eq] at e
  simpa only [Option.isSome_map,Option.isSome_some] using congrArg Option.isSome e.symm

private theorem eval_some {f : Nat → Nat} (h : (branch s).Branch (start n) f)
    (k : Nat) : ∃ a, eval s ((List.range k).map f) (some (start n)) = some a := by
  have ok := (valid_iff s _ _).mp (h k)
  cases eq : eval s ((List.range k).map f) (some (start n)) with
  | none => rw [eq] at ok; contradiction
  | some a => exact ⟨a,rfl⟩

/-- From a branch one can choose the actual score functions obtained from
the initial state. Only their finite observations have to be in the model. -/
theorem states_of_branch {f : Nat → Nat} (hf : M.Fun f)
    (h : (branch s).Branch (start n) f) :
    ∃ g : Nat → State, M.Fun (fun k => pack s (g k)) ∧
      g 0 = start n ∧ ∀ j, R s (g (j+1)) (g j) := by
  choose g hg using eval_some h
  refine ⟨g,?_,Option.some.inj (hg 0).symm,?_⟩
  · have u : Primrec (fun p => evalB s p (some (pack s (start n)))) :=
      primrec_evalB (Primrec.const s) Primrec.id (Primrec.const _)
    have tab := hf.range_map.postcomp u
    unfold Fun at tab
    refine (tab.comp (Primrec.fst.pair (Primrec.option_some.comp Primrec.snd))).of_eq ?_
    intro z
    have e := evalB_pack s ((List.range z.1).map f) (some (start n))
    rw [hg,Option.map_some,Option.map_some] at e
    simp only [e,Option.some.injEq]
  · intro j
    apply round_iff.mpr
    refine ⟨f j,?_⟩
    have last := hg (j+1)
    have prev := hg j
    unfold eval at last prev
    rw [List.range_succ,List.map_append,List.map_singleton,List.foldl_append,prev] at last
    exact last

theorem boxes_of_states {g : Nat → State} (h : M.Fun (fun k => pack s (g k)))
    (h₀ : g 0 = start n) (step : ∀ j, R s (g (j+1)) (g j)) :
    ∃ v : Nat → Box, M.Fun v ∧ v 0 = pack s (start n) ∧
      ∀ j, ∃ i, finishB s i (some (v j)) = some (v (j+1)) := by
  refine ⟨_,h,congrArg (pack s) h₀,fun j => ?_⟩
  obtain ⟨i,e⟩ := round_iff.mp (step j)
  refine ⟨i,?_⟩
  simpa only [Option.map_some,e] using finishB_pack s i (some (g j))

theorem geom_runs_iff (M : Ideal) (s : Nat) :
    M.WO (geomComparator s) ↔
    ¬ ∃ n, ∃ g : Nat → Box, M.Fun g ∧ g 0 = pack s (start n) ∧
      ∀ j, ∃ i, finishB s i (some (g j)) = some (g (j+1)) := by
  rw [M.geom_iff]
  apply not_congr
  constructor
  · rintro ⟨n,f,hf,b⟩
    obtain ⟨g,hg,h₀,step⟩ := states_of_branch (n := n) (s := s) hf b
    exact ⟨n,boxes_of_states hg h₀ step⟩
  · rintro ⟨n,g,hg,h₀,step⟩
    exact ⟨n,branch_of_boxes hg h₀ step⟩

theorem geom_states_iff (M : Ideal) (s : Nat) :
    M.WO (geomComparator s) ↔
    ¬ ∃ n, ∃ g : Nat → State, M.Fun (fun k => pack s (g k)) ∧
      g 0 = start n ∧ ∀ j, R s (g (j+1)) (g j) := by
  rw [M.geom_iff]
  apply not_congr
  constructor
  · rintro ⟨n,f,hf,b⟩
    exact ⟨n,states_of_branch hf b⟩
  · rintro ⟨n,g,hg,h₀,step⟩
    obtain ⟨v,hv,v₀,next⟩ := boxes_of_states hg h₀ step
    exact ⟨n,branch_of_boxes hv v₀ next⟩

end OneY.PairPTO.Ideal

#print axioms OneY.PairPTO.Ideal.geom_runs_iff
#print axioms OneY.PairPTO.Ideal.geom_states_iff
