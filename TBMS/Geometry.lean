import TBMS.BandsCopy
import TBMS.BandsCoordinates
import TBMS.RowCarriers
import TBMS.ReflectionDescent

/-! A finite ordinal partition and its normalized matrix, computed from native
columns. The labels of the finite rows are their upper endpoints. The matrix
stores coefficients sampled at the corresponding lower endpoints. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS
open scoped Ordinal

noncomputable section

def endpoints (M : HeightModel) (x : Expr) : Finset Ordinal :=
  ((x.columns.flatMap fun c => (columnVerticals c).map (wordHeight M)).toFinset).erase 0

theorem mem_endpoints {M : HeightModel} {x : Expr} {r : Ordinal} :
    r ∈ endpoints M x ↔ r ≠ 0 ∧ ∃ c ∈ x.columns, ∃ v ∈ columnVerticals c, wordHeight M v = r := by
  simp [endpoints]

def upper (s : Finset Ordinal) (j : Fin s.card) : Ordinal :=
  (s.orderIsoOfFin rfl j).val

theorem upper_mem (s : Finset Ordinal) (j : Fin s.card) : upper s j ∈ s :=
  (s.orderIsoOfFin rfl j).property

theorem upper_increasing (s : Finset Ordinal) : StrictMono (upper s) :=
  fun _ _ h => (s.orderIsoOfFin rfl).strictMono h

def starts (s : Finset Ordinal) : List Ordinal :=
  List.ofFn fun j : Fin s.card =>
    if h : j.val = 0 then 0 else upper s ⟨j.val-1, by omega⟩

@[simp] theorem length_starts (s : Finset Ordinal) : (starts s).length = s.card := by simp [starts]

private theorem grid_uniform (M : HeightModel) (s : Finset Ordinal) (x : Expr) :
    UniformHeight s.card (bandMatrix M (starts s) x.columns) := by
  intro c hc
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
  simp [sampled]

def normalized (M : HeightModel) (s : Finset Ordinal) (x : Expr) : ValidArray where
  raw := trimZeroRows (bandMatrix M (starts s) x.columns)
  rectangular_eq := rectangular_trimZeroRows
    (rectangular_iff_exists_uniformHeight.mpr ⟨_, grid_uniform M s x⟩)
  trimmed_eq := trimZeroRows_idempotent _

@[simp] theorem width (M : HeightModel) (s : Finset Ordinal) (x : Expr) :
    (normalized M s x).raw.length = x.columns.length := by
  simp [normalized, length_trimZeroRows, bandMatrix]

theorem supported (M : HeightModel) (s : Finset Ordinal) (x : Expr)
    {j i k : Nat} (h : isAncestor (normalized M s x).raw j i k = true) : j < s.card := by
  obtain ⟨a,_,hi,_,_⟩ := ancestor_entries_lt h
  by_contra! beyond
  have trim := (trimHeight_le_of_uniform (grid_uniform M s x)).trans beyond
  change entry? (trimZeroRows _) i j = some a at hi
  rw [entry?_trimZeroRows_eq_none_of_le _ _ _ trim] at hi
  contradiction

def physicalHeight (M : HeightModel) (c : Column) : Ordinal :=
  ((columnVerticals c).getLast?.map (wordHeight M)).getD 0

def finalHeight (M : HeightModel) : Expr → Ordinal
  | .nil => 0
  | .snoc _ c => physicalHeight M c

theorem finalHeight_zero_or_mem (M : HeightModel) (x : Expr) :
    finalHeight M x = 0 ∨ finalHeight M x ∈ endpoints M x := by
  cases x with
  | nil => exact .inl rfl
  | snoc p c =>
    cases e : (columnVerticals c).getLast? with
    | none => exact .inl (by simp [finalHeight, physicalHeight, e])
    | some v =>
      simp only [finalHeight, physicalHeight, e, Option.map_some, Option.getD_some]
      by_cases zero : wordHeight M v = 0
      · exact .inl zero
      · refine .inr (mem_endpoints.mpr ⟨zero, c, by simp [Expr.columns], v, ?_, rfl⟩)
        obtain ⟨p, he⟩ := List.getLast?_eq_some_iff.mp e
        simp [he]

def heightBound (M : HeightModel) (x : Expr) : Ordinal := (endpoints M x).sup id

theorem word_lt_omega_one (M : HeightModel) (adm : Admissible M) (v : Vertical)
    (cert : ∀ h ∈ v, M.admits h) : wordHeight M v < ω₁ := by
  induction v with
  | nil => exact (Cardinal.isSuccLimit_omega 1).bot_lt
  | cons h hs ih =>
    have hr := (adm.faithful h (cert h (.head _))).trans_lt (rank_lt_omega_one _)
    exact Ordinal.isPrincipal_add_omega 1 hr (ih (fun k hk => cert k (.tail h hk)))

theorem bound_lt_omega_one (M : HeightModel) (adm : Admissible M) (x : Expr)
    (heads : ∀ c ∈ x.columns, Admitted M c.entries) : heightBound M x < ω₁ := by
  apply (Finset.sup_lt_iff (by exact (Cardinal.isSuccLimit_omega 1).bot_lt)).mpr
  intro t ht
  obtain ⟨_,c,hc,v,hv,rfl⟩ := mem_endpoints.mp ht
  have cert := (columnVerticals_canonical M c (heads c hc) v hv).1
  exact word_lt_omega_one M adm v cert

/-- The state passed to finite-band semantic reflection uses actual
TBMS endpoints, sampled coefficients and actual last-column height. -/
def encode (M : HeightModel) (x : Expr) (live : x ≠ .nil) (Θ : Ordinal)
    (bound : heightBound M x ≤ Θ) : TBMS.BandMatrix Θ where
  matrix := normalized M (endpoints M x) x
  nonempty := by cases x <;> simp_all [Expr.columns]
  count := (endpoints M x).card
  endpoint j := ⟨upper (endpoints M x) j,
    (Finset.le_sup (f := id) (upper_mem _ j)).trans bound⟩
  increasing := fun _ _ h => upper_increasing _ h
  supported := supported M _ x
  lastHeight := ⟨finalHeight M x, by
    change finalHeight M x ≤ Θ
    rcases finalHeight_zero_or_mem M x with z | hm
    · exact z ▸ zero_le
    · exact (Finset.le_sup (f := id) hm).trans bound⟩

end
end TBMS.Geometry
