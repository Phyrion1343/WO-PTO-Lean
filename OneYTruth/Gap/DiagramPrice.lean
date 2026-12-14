import OneYTruth.Gap.DiagramCode

/-!
# Comparing a realized formal key against an arbitrary profile

A realized vertex is strictly below the height. The reference key is
arbitrary and may contain the height ordinal as an ordinary digit. That
digit and the top marker have the same strict lower section among
realized digits, but opposite behavior when testing equality to top.
-/
namespace OmegaY.PTO.Gap.Thin.DiagramCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U : Type} {V : ℕ → U → U → Prop}
    {H : HeadData V} {A : Raw (Tests V)} {k r : ℕ}

def ref (i : Fin k) : ℕ := sl (k+i.val) + 2

theorem stable {σ τ : ℕ → U} (v : Vary (digits k) σ τ V) (i : Fin k) : τ (ref i) = σ (ref i) := by
  apply v.2
  intro e
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp e
  unfold ref var sl at eq
  omega

theorem fresh (i : Fin k) : 32 ≤ ref i := by unfold ref sl; omega

theorem constant (V : ℕ → U → U → Prop) (P : Prop) : RowMatrix.Small V (fun _ => P) := by
  have e := Small.eq (V := V) (i := 0) (j := 0) (by decide) (by decide)
  by_cases p : P
  · exact e.congr fun _ => iff_of_true rfl p
  exact e.neg.congr fun _ => iff_of_false (fun h => h rfl) p

def earlier (j : Fin r) (p : Profile k r (Axis H)) (V : ℕ → U → U → Prop)
    (σ : ℕ → U) :=
  j < (ofLex p).1 ∨ j = (ofLex p).1 ∧
    ∃ i : Fin k, Mem V (σ (var i)) (σ (ref i)) ∧
      ∀ l : Set.Iio i, (ofLex p).2 l.val ≠ ↑(a H) ∧ σ (var l.val) = σ (ref l.val)

theorem earlier_small (j : Fin r) (p : Profile k r (Axis H)) :
    RowMatrix.Small V (earlier j p V) := by
  have b (i : Fin k) : var i ≠ 2 := by unfold var sl; omega
  have c (i : Fin k) : ref i ≠ 2 := by have := fresh i; omega
  exact (constant V _).or ((constant V _).and (Small.any fun i : Fin k =>
    (Small.mem (b i) (c i)).and (Small.all fun l : Set.Iio i =>
      (constant V _).and (Small.eq (b l.val) (c l.val)))))

theorem mark_lt {x : WithTop (Axis H)} (l : ValidDigit H x) (y : WithTop (Axis H)) :
    Mem V (mark H x) (mark H y) ↔ x < y := by
  cases x with
  | top =>
    cases y with
    | top => exact iff_of_false (irreflexive H _) (lt_irrefl _)
    | coe v => exact iff_of_false (fun m => (le_height H v).not_gt m) (not_lt_of_ge le_top)
  | coe u =>
    cases y with
    | top => exact iff_of_true (l u rfl) (WithTop.coe_lt_top _)
    | coe v => exact (Axis.lt_iff u v).symm.trans WithTop.coe_lt_coe.symm

theorem mark_eq {x : WithTop (Axis H)} (l : ValidDigit H x) (y : WithTop (Axis H)) :
    (y ≠ ↑(a H) ∧ mark H x = mark H y) ↔ x = y := by
  constructor
  · rintro ⟨ne,e⟩
    refine mark_inj l ?_ e
    intro u h
    exact (le_height H u).lt_of_ne (fun eq => ne (eq ▸ h))
  rintro rfl
  exact ⟨fun e => (l _ e).ne rfl,rfl⟩

theorem earlier_iff (j : Fin r) (p : Profile k r (Axis H)) (q : Key k (Axis H))
    (low : ∀ i, ValidDigit H (q i)) (σ : ℕ → U) (e : ∀ i, σ (var i) = mark H (q i))
    (s : ∀ i, σ (ref i) = mark H ((ofLex p).2 i)) :
    earlier j p V σ ↔ InternalHull.Price j q < p := by
  rw [earlier,Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun i => ?_))
  rw [e,s,mark_lt (low i)]
  constructor
  · rintro ⟨a,d⟩
    refine ⟨fun l lt => ?_,a⟩
    have g := d ⟨l,lt⟩
    rw [e,s] at g
    exact (mark_eq (low l) _).mp g
  rintro ⟨d,a⟩
  refine ⟨a,fun l => ?_⟩
  rw [e,s]
  exact (mark_eq (low l.val) _).mpr (d _ l.property)

#print axioms earlier_iff
end OmegaY.PTO.Gap.Thin.DiagramCode
