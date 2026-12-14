import OneYTruth.Gap.NameBudget

/-!
# Minimal counterexamples for classes of names

A least birth stage for a definable class gives a witness with
no class member anywhere below it on a nonempty finite membership
path. The witness is not obtained by separating a new set in the
target with a background predicate.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
open Levels.History Certificates Parse
attribute [local instance] indexOrder
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {Δ : Set (Z → U)} {k : ℕ}
  {u v w : X → W} {C : Coding H T}

theorem Input.advance {i : X → Index H k} (h : Input H Γ i) {f : Index H k → W}
    (r : ∀ {Y : Type} {Δ : Set (Y → U)} (j : Y → Index H k),
      Input H Δ j → C.Computed Δ (fun y => f (j y))) :
    C.Computed Γ (fun x => f (HeadClock.advance H (i x))) := by
  let old := fun v : Old V => v.val
  let π := fun z : (X × Old V) × O H => ((z.1.1,z.2),z.1.2)
  have q : Def V (up (up Γ old) (digit H))
      (fun z => f (setLast H (i z.1.1) z.2) = C.read z.1.2) := by
    refine Def.comp (r _ h.set) π ?_
    rintro _ (rfl|⟨⟨_,c⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    rcases c with rfl|⟨t,rfl⟩
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  exact ((Point.of_digit (x := fun z => last H (i z)) (h.rest (Fin.last k))).next.fst old).bind
    (digit_bound H) (S := fun z => f (setLast H (i z.1.1) z.2) = C.read z.1.2) q

namespace Coding
def Unary (C : Coding H T) (Q : W → Prop) :=
  Def V {fun x : Old V => x.val} (fun x => Q (C.read x))

def Binary (C : Coding H T) (R : W → W → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {u v : X → W}, C.Computed Γ u → C.Computed Γ v →
    Def V Γ (fun x => R (u x) (v x))

theorem Unary.comp {a : X → Old V} {Q : W → Prop} (h : C.Unary Q) (t : Term Γ (fun x => (a x : Old V).val)) :
    Def V Γ (fun x => Q (C.read (a x))) :=
  Def.comp h a (by rintro _ rfl; exact t)

theorem Unary.old {Q : W → Prop}
    (r : ∀ {X : Type} {Γ : Set (X → U)} {u : X → W}, C.Computed Γ u →
      Def V Γ (fun x => Q (u x))) : C.Unary Q :=
  r (Computed.raw (a := id) C (.inl rfl))

end Coding

namespace Model
variable {Y F J N : Type}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P} (M : Model H k S P)
  {Q : S.Obj → Prop}

def New (i : Index H k) (x : S.Obj) :=
  Mem P x (M.level (advance H i)) ∧ ¬ Mem P x (M.level i)

theorem new_iff (i : Index H k) (x : S.Obj) : M.New i x ↔ S.Born x i := by
  rw [New,M.level_show,M.level_show]
  constructor
  · rintro ⟨⟨u,l,rfl⟩,n⟩
    exact ⟨⟨u,rfl,((index_trichotomy H _ _).mp l).eq_of_not_lt
      (fun h => n ⟨_,h,rfl⟩)⟩,n⟩
  exact fun h => ⟨(S.born_test h _).mpr (advance_gt H i),h.2⟩

theorem birth_read (q : Query S C) (d : C.Unary Q) :
    Readable H k (fun i => ∃ x, M.New i x ∧ Q x) := by
  intro Y Δ i a b
  have h : Input H Δ i := ⟨a,b⟩
  have u := h.advance (C := C) (f := M.level) (fun _ h => M.level_query q h)
  refine Coding.Computed.ex (C := C) (P := fun y x => M.New (i y) x ∧ Q x) ?_
  have z := Coding.Computed.new C Δ
  exact ((z.mem (u.fst _)).and (z.mem ((M.level_query q h).fst _)).neg).and
    (d.comp (a := Prod.snd) (Term.snd _ _))

theorem path {x y : S.Obj} {n : ℕ} {i : Index H k} (h : Parse.Descent.Path P n x y)
    (m : Mem P x (M.level i)) : Mem P y (M.level i) := by
  induction n generalizing x with
  | zero => exact (show x = y from h) ▸ m
  | succ _ ih =>
    obtain ⟨z,l,t⟩ := h
    exact ih t ((M.tower.step i).tr _ m _ l)

include M
theorem least (q : Query S C) (d : C.Unary Q) (non : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ n y, Parse.Descent.Path P (n+1) x y → ¬Q y := by
  obtain ⟨x,p⟩ := non
  obtain ⟨i,t⟩ := S.born_exists M.rows.least x
  obtain ⟨j,⟨u,m,a⟩,l⟩ := least_address
    (P := fun i => ∃ x, M.New i x ∧ Q x) (M.birth_read q d) ⟨i,x,(M.new_iff i _).mpr t,p⟩
  refine ⟨_,a,?_⟩
  rintro n y ⟨z,h,r⟩ b
  have s := (M.new_iff _ _).mp m
  have mz : Mem P z (M.level j) := by
    obtain ⟨v,rfl,rfl⟩ := s.1
    rw [M.rows.member] at h
    exact (M.level_show _ _).mpr (S.earlier h)
  obtain ⟨k',e⟩ := S.born_exists M.rows.least y
  have visited := (M.level_show _ _).mp (M.path r mz)
  exact l _ ((S.born_test e _).mp visited) ⟨_,(M.new_iff _ _).mpr e,b⟩

theorem induction (q : Query S C) (d : C.Unary Q)
    (step : ∀ x, (∀ y, Mem P y x → Q y) → Q x) : ∀ x, Q x := by
  intro x
  by_contra no
  have neg : C.Unary (fun x => ¬Q x) := Def.neg d
  obtain ⟨u,h,n⟩ := M.least q neg ⟨x,no⟩
  exact h (step _ fun y t => not_not.mp (n 0 _ ⟨y,t,rfl⟩))

#print axioms birth_read
#print axioms least
#print axioms induction
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
