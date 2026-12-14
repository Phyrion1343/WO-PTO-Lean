import OneYTruth.Gap.HullCatalog
import OneYTruth.Gap.PacketNest

/-!
# Old levels in the first block of the name hierarchy

The old head only supplies a constructibility history for each object.
A least bad row argument shows that any history witnessing the
constructibility of an ordinal runs strictly past that ordinal. This
provides rows at every old ordinal, including nonstandard indices.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullTriangle HullCatalog
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  (H : HeadData V) (vl : Constructible Truth.checks (part V))

theorem early_bound {i j : O H} {a d t : Old V}
    (h : HullCatalog.Run H i a d t) (m : Mem (part V) (obj H j) a) : j < i := by
  let bad (i : O H) := ∃ a d t, HullCatalog.Run H i a d t ∧
    ∃ j, Mem (part V) (obj H j) a ∧ ¬ j < i
  have defn : Def V {mark} bad := by
    have l : Term {mark} (mark (H := H)) := .inl rfl
    refine exOld H ?_
    intro Y Δ π b a w
    refine exOld H ?_
    intro Z Θ ρ c d u
    refine exOld H ?_
    intro S Λ τ f t v
    let k := c.trans f
    let g := b.trans k
    refine (run_def (i := π ∘ ρ ∘ τ) (g.term l) (k.term w) (f.term u) v).and ?_
    refine exOrd ?_
    intro T Ξ σ n j s
    exact (mem_old_def (x := obj H ∘ j) s ((k.trans n).term w)).and
      (lt_mark (x := j) (y := π ∘ ρ ∘ τ ∘ σ) s ((g.trans n).term l)).neg
  by_contra no
  obtain ⟨i,⟨a,d,t,⟨c,g,b,run,row⟩,j,m,fail⟩,least⟩ := least_ord defn
    ⟨i,a,d,t,h,j,m,no⟩
  obtain ⟨through,_,_,vac,lim,suc⟩ := run.2.2.2.1 _ _ _ _ row
  by_cases e : Levels.Vacant (part V) (obj H i)
  · exact vac e _ m
  by_cases p : ∃ u, Levels.Before (part V) u (obj H i)
  · obtain ⟨u,before⟩ := p
    obtain ⟨k,l,rfl⟩ := (old_mem H u i).mp before.1
    obtain ⟨a₀,d₀,t₀,row₀⟩ := run.2.2.1 _ (.inl (through.down run.1 before.1))
    obtain ⟨_,_,_,ext⟩ := (suc _ before _ _ _ row₀).1 _ m
    have kj : k < j := l.trans_le (le_of_not_gt fail)
    exact least _ l ⟨a₀,d₀,t₀,⟨c,g,b,run,row₀⟩,k,((ext (obj H k)).mp kj).1,lt_irrefl _⟩
  obtain ⟨u,w,a₀,d₀,t₀,row₀,m₀⟩ := (lim ⟨e,p⟩ _).mp m
  obtain ⟨k,l,rfl⟩ := (old_mem H u i).mp w
  exact least _ l ⟨a₀,d₀,t₀,⟨c,g,b,run,row₀⟩,j,m₀,fun h => fail (h.trans l)⟩

include vl in
theorem early_exists (i : O H) : ∃ a d t, HullCatalog.Run H i a d t := by
  obtain ⟨c,g,b,h,m⟩ := vl (obj H i)
  rw [Truth.local_exact] at h
  obtain ⟨v,s,p⟩ := h.2.2.2.2
  have l := early_bound H (i := asOrd H c h.1) ⟨c,g,b,h,p⟩ m
  obtain ⟨a,d,t,row⟩ := h.2.2.1 (obj H i) (.inl l)
  exact ⟨a,d,t,c,g,b,h,row⟩

noncomputable def Early (i : O H) : Old V := (early_exists H vl i).choose
noncomputable def EarlyNext (i : O H) : Old V := Early H vl (next H i)

theorem early_spec (i : O H) : ∃ d t, HullCatalog.Run H i (Early H vl i) d t :=
  (early_exists H vl i).choose_spec

theorem early_eq {i : O H} {a d t : Old V} (r : HullCatalog.Run H i a d t) :
    Early H vl i = a := by
  obtain ⟨_,_,s⟩ := early_spec H vl i
  exact (HullCatalog.same s r).1

theorem early_defines (i : O H) :
    ∃ d t, Truth.RowTest (part V) (Early H vl i) d t ∧
      Levels.Def (part V) (Truth.tests (part V)) (EarlyNext H vl i) (Early H vl i) d t := by
  obtain ⟨v,s,c,g,b,r,row⟩ := early_spec H vl (next H i)
  have p := r.2.2.2.1 _ _ _ _ row
  have before : Levels.Before (part V) (obj H i) (obj H (next H i)) :=
    ⟨lt_next H _,fun x => (succ H i x).mp⟩
  obtain ⟨a,d,t,q⟩ := r.2.2.1 _ (.inl (p.1.down r.1 before.1))
  rw [early_eq H vl (i := i) (a := a) (d := d) (t := t) ⟨c,g,b,r,q⟩]
  exact ⟨d,t,(r.2.2.2.1 _ _ _ _ q).2.2.1,p.2.2.2.2.2 _ before _ _ _ q⟩

#print axioms early_defines

/-- Free slots 3 and 4 for the ordinal and the level. -/
def earlyCode : Formula :=
  .ex 0 (.ex 1 (.ex 2 (.ex 5 (.ex 6 (.and (Levels.history Truth.checks)
    (Levels.atRow 3 4 5 6))))))

/-- Free slots 8 and 4 for the ordinal and the next level. -/
def earlyNextCode : Formula := .ex 3 (.and (Check.succOf 8 3) earlyCode)

theorem earlyCode_matrix : Matrix false earlyCode := by
  have m : Matrix false (Levels.atRow 3 4 5 6) := .exists' _ rfl (.both (.mem _ _)
    (.exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
      (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))))
  exact .exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (.both (Levels.Syntax.history_matrix Truth.checks) m)))))

theorem earlyNextCode_matrix : Matrix false earlyNextCode :=
  .exists' _ rfl (.both (Pure.succ_matrix _ _) earlyCode_matrix)

variable {σ : ℕ → Old V} {D : (Old V → Prop) → Prop} {ζ : ℕ → Old V → Prop}

theorem earlyCode_real {i : O H} (h : σ 3 = obj H i) :
    earlyCode.Real (part V) D σ ζ ↔ Early H vl i = σ 4 := by
  simp (disch := decide) only [earlyCode,Real,Levels.history_real (Truth.checked _),
    Levels.atRow_real,update_self,update_of_ne,h]
  constructor
  · rintro ⟨c,g,a,d,t,r,q⟩
    exact early_eq H vl (d := d) (t := t) ⟨c,g,a,r,q⟩
  intro e
  obtain ⟨d,t,c,g,a,r,q⟩ := early_spec H vl i
  exact ⟨c,g,a,d,t,r,e ▸ q⟩

theorem earlyNextCode_real {i : O H} (h : σ 8 = obj H i) :
    earlyNextCode.Real (part V) D σ ζ ↔ EarlyNext H vl i = σ 4 := by
  simp (disch := decide) only [earlyNextCode,Real,Check.succ_real,update_self,update_of_ne,h]
  have iff := earlyCode_real H vl (i := next H i) (σ := update σ 3 (obj H (next H i)))
    (D := D) (ζ := ζ) (update_self _ _ _)
  rw [update_of_ne (by decide : (4 : ℕ) ≠ 3)] at iff
  constructor
  · rintro ⟨j,p,r⟩
    obtain rfl : j = obj H (next H i) :=
      Image.ext H.model fun x => (p x).trans (succ H i x).symm
    exact iff.mp r
  exact fun e => ⟨_,succ H i,iff.mpr e⟩

theorem early_def {i : X → O H} {a : X → Old V}
    (l : Term Γ (fun z => mark (i z))) (w : Term Γ (fun z => (a z).val)) :
    Def V Γ (fun z => Early H vl (i z) = a z) := by
  let τ := fun n (z : X) => if n = 3 then obj H (i z) else a z
  have ok (n) : Term Γ (fun z => (τ n z).val) := by
    unfold τ; split_ifs <;> first | exact l | exact w
  exact (Def.head H earlyCode_matrix τ ok).congr fun z => earlyCode_real H vl (i := i z) rfl

theorem earlyNext_def {i : X → O H} {a : X → Old V}
    (l : Term Γ (fun z => mark (i z))) (w : Term Γ (fun z => (a z).val)) :
    Def V Γ (fun z => EarlyNext H vl (i z) = a z) := by
  let τ := fun n (z : X) => if n = 8 then obj H (i z) else a z
  have ok (n) : Term Γ (fun z => (τ n z).val) := by
    unfold τ; split_ifs <;> first | exact l | exact w
  exact (Def.head H earlyNextCode_matrix τ ok).congr fun z => earlyNextCode_real H vl (i := i z) rfl

#print axioms earlyNext_def

end OmegaY.PTO.Gap.Thin.HeadClock
