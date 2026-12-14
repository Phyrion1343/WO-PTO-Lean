import OneYTruth.Gap.Transfer

/-!
# The set-theoretic part of the thin presentation

Use the object-only fragment of the same calculus as the reduct. The
schemata below use *pure membership* matrices, never a program symbol or
the predicate for the old part. Bounded quantifiers do not rebind their
own bound. Old formulas have their own quantifier and assignment guards.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct
open Function Formula

def bel (x y : ℕ) : Formula := .rel 0 x y
def tag (r x : ℕ) : Formula := .rel r x x
def iffF (p q : Formula) := (p.imp q).and (q.imp p)
def alt (p q : Formula) := (p.neg.and q.neg).neg
def bounded (x y : ℕ) (p : Formula) := Formula.ex x ((bel x y).and p)

/-- The Boolean flag requires bounded quantification when true. -/
inductive Matrix (small : Bool) : Formula → Prop
  | eq (x y) : Matrix small (.eq x y)
  | mem (x y) : Matrix small (bel x y)
  | neg {p} : Matrix small p → Matrix small (.neg p)
  | both {p q} : Matrix small p → Matrix small q → Matrix small (.and p q)
  | exists' {p} (x) : small = false → Matrix small p → Matrix small (.ex x p)
  | bd {p} (x y) : x ≠ y → Matrix small p → Matrix small (bounded x y p)

variable {small : Bool} {p q : Formula} {U W : Type}
  {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {D : (U → Prop) → Prop} {E : (W → Prop) → Prop}
  {σ : ℕ → U} {ρ : ℕ → W} {ζ : ℕ → U → Prop} {θ : ℕ → W → Prop}

theorem Matrix.first (m : Matrix small p) : p.firstOrder := by
  induction m <;> simp_all [bounded,bel,firstOrder]

/-- Delta-zero absoluteness needs inverse images of actual members,
not that every object in the target is represented. -/
theorem Matrix.absolute (m : Matrix true p) (e : U ↪ W)
    (faithful : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (a : ∀ i, e (σ i) = ρ i) : p.Real V D σ ζ ↔ p.Real T E ρ θ := by
  induction m generalizing σ ρ with
  | eq x y => rw [Real,Real,← a,← a,e.injective.eq_iff]
  | mem x y =>
    change Mem V _ _ ↔ Mem T _ _
    rw [faithful,a,a]
  | neg _ ih => exact not_congr (ih a)
  | both _ _ ih jh => exact and_congr (ih a) (jh a)
  | exists' x h => cases h
  | bd x y ne _ ih =>
    have f (u : U) (i) : e (update σ x u i) = update ρ x (e u) i := by
      by_cases hi : i = x
      · subst i; simp
      simp only [update_of_ne hi,a]
    simp only [bounded,bel,Real,update_self,update_of_ne ne.symm]
    constructor
    · rintro ⟨u,hu,ok⟩
      exact ⟨e u,a y ▸ (faithful u (σ y)).mp hu,(ih (f u)).mp ok⟩
    · rintro ⟨v,hv,ok⟩
      rw [← a y] at hv
      obtain ⟨u,rfl⟩ := down _ _ hv
      exact ⟨u,(faithful _ _).mpr hv,(ih (f u)).mpr ok⟩

def extensional : Formula := .imp (.all 2 (iffF (bel 2 0) (bel 2 1))) (.eq 0 1)
def pairAx : Formula := .ex 2 (.all 3 (iffF (bel 3 2) (alt (.eq 3 0) (.eq 3 1))))
def unionAx : Formula := .ex 1 (.all 2 (iffF (bel 2 1) (bounded 3 0 (bel 2 3))))
def select (p : Formula) : Formula :=
  .ex 2 (.all 0 (iffF (bel 0 2) ((bel 0 1).and p)))

/-- 0 is the argument, 1 the value, 2 the domain. 3 and 4 are fresh. -/
def replaceAx (p : Formula) : Formula :=
  .imp (.all 0 (.imp (bel 0 2) (.ex 4 (.all 1 (iffF p (.eq 1 4))))))
    (.ex 3 (.all 1 (iffF (bel 1 3) (bounded 0 2 p))))

def nameAx (r : ℕ) : Formula :=
  .ex 0 (.all 1 (iffF (tag r 1) (.eq 1 0)))
def transSet (x : ℕ) : Formula :=
  .all 10 (.imp (bel 10 x) (.all 11 (.imp (bel 11 10) (bel 11 x))))
def ordSet (x : ℕ) : Formula :=
  .and (transSet x) (.all 12 (.imp (bel 12 x) (transSet 12)))
def inductiveSet (x : ℕ) : Formula :=
  .and (bounded 10 x (.all 11 (.neg (bel 11 10))))
    (.all 10 (.imp (bel 10 x)
      (bounded 11 x (.all 12 (iffF (bel 12 11) (alt (bel 12 10) (.eq 12 10)))))))
def infinityAx : Formula := .ex 0 (inductiveSet 0)
def omegaAx : Formula :=
  .imp (tag 7 0) (.and (inductiveSet 0)
    (.all 1 (.imp (inductiveSet 1) (.all 2 (.imp (bel 2 0) (bel 2 1))))))
def numbers : Formula := .imp (tag 7 0) (iffF (number 1) (bel 1 0))
def oldAx : Formula := .imp (tag 3 0) (iffF (tag 9 1) (bel 1 0))
def headTrans : Formula := .imp (tag 3 0) (transSet 0)
def sameOmega : Formula := .imp (tag 7 0) (tag 9 0)
def heightAx : Formula :=
  .imp (tag 5 0) (iffF (bel 1 0) (.and (tag 9 1) (ordSet 1)))

inductive Basic (small : Bool) : Formula → Prop
  | ext : Basic small extensional
  | empty : Basic small emptyAx
  | pair : Basic small pairAx
  | union : Basic small unionAx
  | infinity : Basic small infinityAx
  | reg : Basic small regAx
  | sep {p : Formula} : Matrix small p → ¬p.free false 2 → Basic small (select p)

theorem Basic.first (h : Basic small p) : p.firstOrder := by
  cases h with
  | sep m _ => exact ⟨⟨trivial,⟨trivial,m.first⟩⟩,⟨⟨trivial,m.first⟩,trivial⟩⟩
  | _ => simp [extensional,pairAx,unionAx,emptyAx,infinityAx,regAx,inductiveSet,
      bounded,iffF,alt,bel,firstOrder,Formula.all,Formula.imp]


abbrev Old (V : ℕ → U → U → Prop) := {x : U // V 9 x x}
def part (V : ℕ → U → U → Prop) (i : ℕ) (x y : Old V) := V i x.val y.val

def restrict : Formula → Formula
  | .eq x y => .eq x y
  | .rel r x y => .rel r x y
  | .neg p => .neg (restrict p)
  | .and p q => .and (restrict p) (restrict q)
  | .ex i p => .ex i (.and (tag 9 i) (restrict p))
  | _ => .eq 0 0

def oldGuard : ℕ → Formula
  | 0 => .eq 0 0
  | i+1 => .and (oldGuard i) (tag 9 i)

def inside (p : Formula) := (oldGuard (width p)).imp (restrict p)

theorem inside_first (p : Formula) : (inside p).firstOrder := by
  have a (n) : (oldGuard n).firstOrder := by induction n <;> simp_all [oldGuard,tag,firstOrder]
  refine ⟨a _,?_⟩
  induction p <;> simp_all [restrict,tag,firstOrder]

theorem guard_iff (k) : (oldGuard k).Real V D σ ζ ↔ ∀ i, i < k → V 9 (σ i) (σ i) := by
  induction k with
  | zero => simp [oldGuard,Real]
  | succ _ ih =>
    rw [oldGuard,Real,ih]
    exact Nat.forall_lt_succ_right.symm

theorem restrict_real (m : p.firstOrder) {τ : ℕ → Old V}
    {F : (Old V → Prop) → Prop} {ξ : ℕ → Old V → Prop}
    (h : ∀ i, i < width p → σ i = (τ i).val) :
    (restrict p).Real V D σ ζ ↔ p.Real (part V) F τ ξ := by
  induction p generalizing σ τ with
  | eq x y =>
    rw [restrict,Real,Real,h x (by simp [width]),h y (by simp [width])]
    exact Subtype.val_inj
  | rel r x y =>
    rw [restrict,Real,Real,h x (by simp [width]),h y (by simp [width])]
    rfl
  | mem | exSet => exact m.elim
  | neg _ ih => exact not_congr (ih m h)
  | and _ _ ih jh =>
    exact and_congr (ih m.1 fun i l => h i (l.trans_le (le_max_left _ _)))
      (jh m.2 fun i l => h i (l.trans_le (le_max_right _ _)))
  | ex x p ih =>
    have a (u : Old V) (i) (l : i < width p) :
        update σ x u.val i = (update τ x u i).val := by
      by_cases b : i = x
      · subst i; simp
      rw [update_of_ne b,update_of_ne b,h i (l.trans_le (le_max_right _ _))]
    simp only [restrict,Real,tag,update_self]
    constructor
    · rintro ⟨u,hu,ok⟩
      exact ⟨⟨u,hu⟩,(ih m (a ⟨u,hu⟩)).mp ok⟩
    · rintro ⟨u,hu⟩
      exact ⟨u.val,u.property,(ih m (a u)).mpr hu⟩

theorem inside_iff (m : p.firstOrder) (n : Nonempty (Old V)) :
    Valid V (fun _ => True) (inside p) ↔ Valid (part V) (fun _ => True) p := by
  constructor
  · intro h τ ξ _
    have w := h (fun i => (τ i).val) (fun _ _ => False) (fun _ => trivial)
    rw [inside,real_imp,guard_iff] at w
    exact (restrict_real m (fun _ _ => rfl)).mp (w fun i _ => (τ i).property)
  · intro h σ ζ _
    rw [inside,real_imp,guard_iff]
    intro gd
    let τ : ℕ → Old V := fun i =>
      if l : i < width p then ⟨σ i,gd i l⟩ else Classical.choice n
    exact (restrict_real m (τ := τ) (fun i hi => by simp [τ,hi])).mpr
      (h τ (fun _ _ => False) (fun _ => trivial))


theorem real_iffF : (iffF p q).Real V D σ ζ ↔ (p.Real V D σ ζ ↔ q.Real V D σ ζ) := by
  rw [iffF,Real,real_imp,real_imp]
  exact iff_def.symm

theorem real_alt : (alt p q).Real V D σ ζ ↔ p.Real V D σ ζ ∨ q.Real V D σ ζ := by
  simp only [alt,Real]; tauto

theorem real_select (fresh : ¬p.free false 2) :
    (select p).Real V D σ ζ ↔ ∃ y, ∀ x, Mem V x y ↔
      Mem V x (σ 1) ∧ p.Real V D (update σ 0 x) ζ := by
  simp (disch := decide) only [select,Real,real_all,real_iffF,bel,Mem,update_self,
    update_of_ne]
  exact exists_congr fun y => forall_congr' fun x =>
    iff_congr Iff.rfl (and_congr Iff.rfl (by
      rw [update_comm (by decide : (2:ℕ) ≠ 0)]
      exact real_update fresh _))

theorem real_replace (f : ¬p.free false 3) (g : ¬p.free false 4) :
    (replaceAx p).Real V D σ ζ ↔
      ((∀ x, Mem V x (σ 2) → ∃ y, ∀ z, p.Real V D (update (update σ 0 x) 1 z) ζ ↔ z = y) →
        ∃ a, ∀ z, Mem V z a ↔ ∃ x, Mem V x (σ 2) ∧
          p.Real V D (update (update σ 0 x) 1 z) ζ) := by
  simp (disch := decide) only [replaceAx,Real,real_all,real_iffF,real_imp,bounded,bel,Mem,
    update_self,update_of_ne]
  apply imp_congr
  · refine forall_congr' fun x => imp_congr Iff.rfl (exists_congr fun y =>
      forall_congr' fun z => iff_congr ?_ Iff.rfl)
    rw [update_comm (by decide : (4:ℕ) ≠ 1)]
    exact real_update g _
  · refine exists_congr fun y => forall_congr' fun z => iff_congr Iff.rfl
      (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [update_comm (by decide : (3:ℕ) ≠ 1),update_comm (by decide : (3:ℕ) ≠ 0),
      update_comm (by decide : (1:ℕ) ≠ 0)]
    exact real_update f _

inductive Head : Formula → Prop
  | basic {p : Formula} : Basic false p → Head p
  | replace {p : Formula} : Matrix false p → ¬p.free false 3 → ¬p.free false 4 →
      Head (replaceAx p)

theorem Head.first (h : Head p) : p.firstOrder := by
  cases h with
  | basic b => exact b.first
  | replace m _ _ =>
    simp [replaceAx,firstOrder,Formula.imp,Formula.all,iffF,bounded,bel,m.first]

inductive Boundary : Formula → Prop
  | basic {p : Formula} : Basic true p → Boundary p
  | head {p : Formula} : Head p → Boundary (inside p)
  | A : Boundary (nameAx 3)
  | a : Boundary (nameAx 5)
  | omega : Boundary (nameAx 7)
  | dom : Boundary oldAx
  | trans : Boundary headTrans
  | isOmega : Boundary omegaAx
  | num : Boundary numbers
  | shared : Boundary sameOmega
  | height : Boundary heightAx

theorem Boundary.first (h : Boundary p) : p.firstOrder := by
  cases h with
  | basic b => exact b.first
  | head => exact inside_first _
  | _ => simp [nameAx,oldAx,headTrans,omegaAx,numbers,sameOmega,heightAx,transSet,ordSet,
      inductiveSet,tag,number,bounded,iffF,alt,bel,firstOrder,Formula.all,Formula.imp]

#print axioms Matrix.absolute
#print axioms inside_iff
#print axioms real_select
#print axioms real_replace
#print axioms Boundary.first

end OmegaY.PTO.Gap.Thin
