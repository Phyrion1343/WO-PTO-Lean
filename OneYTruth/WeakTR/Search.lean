import OneYTruth.WeakTR.Peaks

/-! A primitive recursive bad-root test and its correctness on legal inputs. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

abbrev Address := ℕ × ℕ × ℕ
def locate (s : Strip) (c : ℕ) :=
  (up s.2 c).bind fun p => if val s.1 c = val s.1 p + 1 then some p else none
def hits (s : Strip) (k c : ℕ) : List Address :=
  (List.range (peak s c)).flatMap fun r =>
    ((locate (row s r) c).map fun p => (k,r,p)).toList
def search (s : List ℕ) (c : ℕ) :=
  ((List.range (sequenceBound s)).flatMap fun k => hits (layer s k) k c).head?

theorem locate_ok {s : Strip} {a : Row} {w c p : ℕ} (d : Represents s a w) (h : c < w) :
    locate s c = some p ↔ a.forest.parent c = some p ∧ a.value c = a.value p + 1 := by
  rw [locate,d.edges _ h]
  cases e : a.forest.parent c with
  | none => simp
  | some z =>
    simp only [Option.bind_some,d.values c h,d.values z ((a.forest.parent_left e).trans h)]
    split <;> simp_all
    rintro rfl
    assumption

theorem hits_ok (t : ZeroY.Expr) {c : ℕ} (h : c < t.values.length) (k : ℕ) (z : Address) :
    z ∈ hits (layer t.values k) k c ↔
      z.1 = k ∧ BadAt (word t) k z.2.1 c z.2.2 := by
  rcases z with ⟨i,r,p⟩
  have d := layer_ok t k
  simp only [hits,List.mem_flatMap,List.mem_range,Option.mem_toList,
    Option.map_eq_some_iff,Prod.mk.injEq,d.peak h]
  constructor
  · rintro ⟨j,_,u,v,rfl,rfl,rfl⟩
    exact ⟨rfl,(locate_ok (d.rows j) h).mp v⟩
  rintro ⟨rfl,b⟩
  exact ⟨r,badAt_row_bound b,p,(locate_ok (d.rows r) h).mpr b,rfl,rfl,rfl⟩

def address (z : RootAddress) : Address := (z.layer,z.row,z.column)

theorem search_eq (t : ZeroY.Expr) {c : ℕ} (h : c < t.values.length) :
    search t.values c = (findBadRoot t.values t.legal c).map address := by
  let l := (List.range (sequenceBound t.values)).flatMap fun k => hits (layer t.values k) k c
  have e (z : Address) : z ∈ l ↔
      z.1 < sequenceBound t.values ∧ BadAt (word t) z.1 z.2.1 c z.2.2 := by
    simp [l,hits_ok t h]
  change l.head? = _
  cases a : findBadRoot t.values t.legal c with
  | none =>
    have emp : rootCandidates (word t) (sequenceBound t.values) c = [] :=
      List.head?_eq_none_iff.mp a
    have q : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨k,r,p⟩ m
      have b := (mem_rootCandidates (word t) (sequenceBound t.values) c
        ⟨k,r,p⟩).mpr ((e _).mp m)
      simp [emp] at b
    rw [q]
    rfl
  | some z =>
    have b := findBadRoot_sound _ _ _ a
    have m : address z ∈ l := (e _).mpr b
    cases g : l.head? with
    | none => exact False.elim (by simp [List.head?_eq_none_iff.mp g] at m)
    | some w =>
      have f := ((e w).mp (List.mem_of_head? g)).2
      have eq := rootAddress_unique (z:=⟨w.1,w.2.1,w.2.2⟩) (w:=z) f b.2
      exact congrArg (fun u => some (address u)) eq

theorem locate_pr : Primrec₂ locate := by
  apply Primrec₂.mk
  unfold locate
  apply Primrec.option_bind (up_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  apply Primrec₂.mk
  have a := Primrec.fst.comp (Primrec.fst.comp (@Primrec.fst (Strip × ℕ) ℕ _ _))
  exact Primrec.ite (Primrec.eq.comp (val_pr.comp a (Primrec.snd.comp Primrec.fst))
    (Primrec.succ.comp (val_pr.comp a Primrec.snd)))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem hits_pr {s : α → Strip} {k c : α → ℕ} (a : Primrec s) (b : Primrec k) (d : Primrec c) :
    Primrec fun x => hits (s x) (k x) (c x) := by
  unfold hits
  apply Primrec.list_flatMap (Primrec.list_range.comp (peak_pr.comp a d))
  apply Primrec₂.mk
  apply Primrec.optionToList.comp
  apply Primrec.option_map (locate_pr.comp (row_pr.comp (a.comp Primrec.fst) Primrec.snd)
    (d.comp Primrec.fst))
  exact Primrec₂.mk ((b.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem bound_pr : Primrec sequenceBound :=
  Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.list_foldl (h:=fun _ z => max z.1 z.2) Primrec.id (Primrec.const 0)
      (Primrec₂.mk (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))))

theorem search_pr : Primrec₂ search := by
  apply Primrec₂.mk
  unfold search
  apply Primrec.list_head?.comp
  apply Primrec.list_flatMap (Primrec.list_range.comp (bound_pr.comp Primrec.fst))
  exact Primrec₂.mk (hits_pr (layer_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    Primrec.snd (Primrec.snd.comp Primrec.fst))

#print axioms search_eq
#print axioms search_pr

end OneY.WeakTR.Chart
