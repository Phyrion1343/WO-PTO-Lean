import OneYTruth.Gap.TupleCode

/-!
# Bounded predicates for a reflection table

A record is a graph on k+2 positions. The last two entries are the
endpoints. The height ordinal in a key position is a top marker. Thus
all coordinates of an actual edge are unambiguous, since the numeric
coordinates are at most the left endpoint, strictly below the height.

All formula witnesses below are pure bounded formulas, with slot 2
fresh for separation. The fixed external dimensions may vary.
-/
namespace OmegaY.PTO.Gap.Thin.RowMatrix
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull EdgeCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical

variable {U : Type} {V : ℕ → U → U → Prop}
    {P Q : (ℕ → U) → Prop} {i j k r : ℕ} {H : HeadData V}

def Small (V : ℕ → U → U → Prop) (P : (ℕ → U) → Prop) : Prop :=
  ∃ p : Formula, Matrix true p ∧ ¬ p.free false 2 ∧ ∀ σ, Sat V p σ ↔ P σ

namespace Small

theorem neg (p : Small V P) : Small V (fun σ => ¬P σ) := by
  obtain ⟨p,m,e,t⟩ := p
  exact ⟨p.neg,.neg m,e,fun σ => not_congr (t σ)⟩

theorem and (p : Small V P) (q : Small V Q) : Small V (fun σ => P σ ∧ Q σ) := by
  obtain ⟨p,m,e,t⟩ := p
  obtain ⟨q,n,d,u⟩ := q
  exact ⟨p.and q,.both m n,fun h => h.elim e d,fun σ => and_congr (t σ) (u σ)⟩

theorem congr (p : Small V P) (eq : ∀ σ, P σ ↔ Q σ) : Small V Q :=
  (show P = Q from funext fun σ => propext (eq σ)) ▸ p

theorem or (p : Small V P) (q : Small V Q) : Small V (fun σ => P σ ∨ Q σ) := by
  apply (p.neg.and q.neg).neg.congr
  intro σ
  tauto

theorem iff (p : Small V P) (q : Small V Q) : Small V (fun σ => P σ ↔ Q σ) := by
  apply ((p.and q).or (p.neg.and q.neg)).congr
  intro σ
  tauto

theorem eq (a : i ≠ 2) (b : j ≠ 2) : Small V (fun σ => σ i = σ j) :=
  ⟨.eq i j,.eq _ _,by simp [free,Ne.symm a,Ne.symm b],fun _ => Iff.rfl⟩

theorem mem (a : i ≠ 2) (b : j ≠ 2) : Small V (fun σ => Mem V (σ i) (σ j)) :=
  ⟨bel i j,.mem _ _,by simp [bel,free,Ne.symm a,Ne.symm b],fun _ => Iff.rfl⟩

theorem entry (a : Delta.Clean i) (b : Delta.Clean j) (c : Delta.Clean k) :
    Small V (fun σ => Graph.Entry V (σ i) (σ j) (σ k)) := by
  refine ⟨Delta.entry i j k,Delta.entry_small a,?_,fun _ => Delta.entry_real a b c⟩
  unfold Delta.Clean at a b c
  simp [Delta.entry,Delta.dbl,bounded,alt,bel,free]
  omega

theorem ex (a : i ≠ 2) (b : j ≠ 2) (n : i ≠ j) (m : Small V P) :
    Small V (fun σ => ∃ u, Mem V u (σ j) ∧ P (update σ i u)) := by
  obtain ⟨p,m,e,t⟩ := m
  refine ⟨bounded i j p,.bd _ _ n m,?_,fun σ => ?_⟩
  · simp [bounded,bel,free,e,Ne.symm a,Ne.symm b]
  simp only [Sat,bounded,bel,Real,update_self,update_of_ne n.symm,Mem]
  exact exists_congr fun _ => and_congr Iff.rfl (t _)

theorem all {I : Type} [Fintype I] {p : I → (ℕ → U) → Prop} (h : ∀ u, Small V (p u)) :
    Small V (fun σ => ∀ u, p u σ) := by
  classical
  have f (s : Finset I) : Small V (fun σ => ∀ u ∈ s, p u σ) := by
    induction s using Finset.induction_on with
    | empty =>
      apply (eq (V := V) (i := 0) (j := 0) (by decide) (by decide)).congr
      simp
    | @insert i s _ ih =>
      apply ((h i).and ih).congr
      simp
  simpa only [Finset.mem_univ,forall_const] using f Finset.univ

theorem any {I : Type} [Fintype I] {p : I → (ℕ → U) → Prop} (h : ∀ u, Small V (p u)) :
    Small V (fun σ => ∃ u, p u σ) := by
  apply (all fun i => (h i).neg).neg.congr
  simp

end Small

def mark (H : HeadData V) : WithTop (Axis H) → U
  | ⊤ => H.height
  | (x : Axis H) => x.val

def num (A : Raw (Tests V)) (i : ℕ) := (Sentence.num A i).val

def Read (V : ℕ → U → U → Prop) (t l b x y : U) (d w : Fin k → U) :=
  ∃ u, Mem V u t ∧ Graph.Entry V u l x ∧ Graph.Entry V u b y ∧
    ∀ i, Graph.Entry V u (d i) (w i)

def record (H : HeadData V) (A : Raw (Tests V)) (T : Fin r → U)
    (j : Fin r) (q : OmegaY.Keys.Key k (Axis H)) (x y : Axis H) :=
  Read V (T j) (num A k) (num A (k+1)) x.val y.val (fun i => num A i.val)
    (fun i => mark H (q i))

def Represents (H : HeadData V) (A : Raw (Tests V)) (T : Fin r → U)
    (R : InternalHull.Rel k r (Axis H)) : Prop :=
  ∀ (j : Fin r) (q : OmegaY.Keys.Key k (Axis H)) (x y : Axis H), x < a H →
    (∀ i (z : Axis H), q i = (↑z : WithTop (Axis H)) → z < a H) →
    (R (InternalHull.Price j q) x y ↔ record H A T j q x y)

def sl (i : ℕ) := 40 + 4*i
def var (i : Fin k) := sl i.val + 2
def Vary (s : Finset ℕ) (σ τ : ℕ → U) (V : ℕ → U → U → Prop) :=
  (∀ i ∈ s, Mem V (τ i) (σ 19)) ∧ ∀ i ∉ s, τ i = σ i

theorem Small.vary (m : Small V P) (s : Finset ℕ) (high : ∀ i ∈ s, 32 ≤ i) :
    Small V (fun σ => ∃ τ, Vary s σ τ V ∧ P τ) := by
  induction s using Finset.induction_on with
  | empty =>
    apply m.congr
    intro σ
    refine ⟨fun t => ⟨σ,⟨by simp,fun _ _ => rfl⟩,t⟩,?_⟩
    rintro ⟨τ,⟨_,h⟩,t⟩
    rwa [show σ = τ from (funext fun i => h i (by simp)).symm]
  | @insert i s n ih =>
    have a : 32 ≤ i := high i (by simp)
    apply (Small.ex (i := i) (j := 19) (by omega) (by decide) (by omega)
      (ih (fun j u => high j (by simp [u])))).congr
    intro σ
    constructor
    · rintro ⟨v,mv,τ,⟨l,e⟩,t⟩
      rw [update_of_ne (show 19 ≠ i by omega)] at l
      refine ⟨τ,⟨?_,?_⟩,t⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|u
        · rw [e _ n,update_self]
          exact mv
        exact l j u
      · intro j hj
        simp only [Finset.mem_insert,not_or] at hj
        rw [e _ hj.2,update_of_ne hj.1]
    rintro ⟨τ,⟨l,e⟩,t⟩
    refine ⟨τ i,l i (by simp),τ,⟨?_,?_⟩,t⟩
    · intro j hj
      rw [update_of_ne (show 19 ≠ i by omega)]
      exact l j (by simp [hj])
    · intro j hj
      by_cases eq : j = i
      · subst j; rw [update_self]
      rw [update_of_ne eq,e _ (by simp [eq,hj])]

def digits (k : ℕ) : Finset ℕ := Finset.univ.image (@var k)

theorem var_inj : Injective (@var k) := by
  intro x y h
  unfold var sl at h
  exact Fin.ext (by omega)

theorem high (z : ℕ) (l : z ∈ digits k) : 32 ≤ z := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
  unfold var sl
  omega

theorem Vary.low {σ τ : ℕ → U} (v : Vary (digits k) σ τ V) (i : ℕ)
    (h : i < 32) : τ i = σ i := v.2 i fun l => h.not_ge (high i l)

theorem Vary.num {σ τ : ℕ → U} (v : Vary (digits k) σ τ V) (i : ℕ) :
    τ (sl i) = σ (sl i) := by
  apply v.2
  intro l
  obtain ⟨u,_,e⟩ := Finset.mem_image.mp l
  unfold var sl at e
  omega

theorem Vary.other {σ τ : ℕ → U} (v : Vary (digits k) σ τ V) (i d : ℕ)
    (hd : d = 1 ∨ d = 3) : τ (sl i + d) = σ (sl i + d) := by
  apply v.2
  intro l
  obtain ⟨u,_,e⟩ := Finset.mem_image.mp l
  unfold var sl at e
  omega

theorem fill (σ : ℕ → U) (g : Fin k → U) (m : ∀ i, Mem V (g i) (σ 19)) :
    ∃ τ, Vary (digits k) σ τ V ∧ ∀ i, τ (var i) = g i := by
  classical
  let τ := fun j => if h : ∃ i : Fin k, var i = j then g h.choose else σ j
  have val (i : Fin k) : τ (var i) = g i := by
    have e : ∃ u : Fin k, var u = var i := ⟨i,rfl⟩
    rw [show τ (var i) = _ from dif_pos e,var_inj e.choose_spec]
  refine ⟨τ,⟨?_,?_⟩,val⟩
  · intro i l
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp l
    rw [val]
    exact m j
  intro i h
  have no : ¬∃ u : Fin k, var u = i := by simpa [digits] using h
  exact dif_neg no

def DigitBound (H : HeadData V) (b : U) : Prop :=
  ∀ t, Mem V t b ↔ Mem V t H.height ∨ t = H.height

theorem digit_bound (H : HeadData V) : ∃ b, DigitBound H b := by
  have p (x y : U) : ∃ u, ∀ t, Mem V t u ↔ t = x ∨ t = y := by
    have q := H.base _ .pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
    simpa (disch := decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,Mem,
      update_self,update_of_ne] using q
  obtain ⟨s,e⟩ := p H.height H.height
  obtain ⟨t,f⟩ := p H.height s
  have q := H.base _ .union (fun _ => t) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,
    update_self,update_of_ne] at q
  obtain ⟨b,u⟩ := q
  refine ⟨b,fun y => (u y).trans ⟨?_,?_⟩⟩
  · rintro ⟨v,l,h⟩
    rcases (f _).mp l with rfl|rfl
    · exact .inl h
    · exact .inr (((e _).mp h).elim id id)
  · rintro (h|rfl)
    · exact ⟨_,(f _).mpr (.inl rfl),h⟩
    · exact ⟨_,(f _).mpr (.inr rfl),(e _).mpr (.inl rfl)⟩

def Row (k j x y : ℕ) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  Read V (σ (sl j + 1)) (σ (sl k)) (σ (sl (k+1))) (σ x) (σ y)
    (fun i : Fin k => σ (sl i.val)) (fun i => σ (var i))

theorem row_small (k j x y : ℕ) (hx : 8 ≤ x ∧ x < 30) (hy : 8 ≤ y ∧ y < 30) :
    Small V (Row k j x y V) := by
  have c : Delta.Clean 30 := .inr (by decide)
  have a (t : ℕ) : Delta.Clean (sl t) := .inr (by unfold sl; omega)
  have b (u : Fin k) : Delta.Clean (var u) := .inr (by unfold var sl; omega)
  have h := (Small.entry (V := V) c (a k) (.inr hx.1)).and
    ((Small.entry c (a (k+1)) (.inr hy.1)).and
      (Small.all fun u : Fin k => Small.entry c (a u.val) (b u)))
  apply (Small.ex (i := 30) (j := sl j + 1) (by decide)
    (by unfold sl; omega) (by unfold sl; omega) h).congr
  simp (disch := omega) only [Row,Read,var,sl,update_of_ne,update_self,implies_true]

variable {A : Raw (Tests V)} {T : Fin r → U} {R : InternalHull.Rel k r (Axis H)}

structure Assigned (A : Raw (Tests V)) (T : Fin r → U) (σ : ℕ → U) : Prop where
  num : ∀ i, σ (sl i) = RowMatrix.num A i
  table : ∀ j, σ (sl j.val + 1) = T j

def setup (A : Raw (Tests V)) (T : Fin r → U) (d : ℕ → U) : ℕ → U :=
  fun i => if i < 40 then d i else
    if (i-40)%4 = 0 then num A ((i-40)/4) else
      if h : (i-40)%4 = 1 ∧ (i-40)/4 < r then T ⟨(i-40)/4,h.2⟩ else d i

theorem assigned (A : Raw (Tests V)) (T : Fin r → U) (d : ℕ → U) : Assigned A T (setup A T d) := by
  constructor
  · intro i
    simp (disch := omega) only [setup,sl,if_neg,if_pos,show (40+4*i-40)/4 = i by omega]
  · intro j
    have a : (sl j.val+1-40)%4 = 1 ∧ (sl j.val+1-40)/4 < r := by unfold sl; omega
    rw [setup,if_neg (by unfold sl; omega),if_neg (by omega),dif_pos a]
    exact congrArg T (Fin.ext (by change (sl j.val+1-40)/4 = j.val; unfold sl; omega))

theorem Assigned.vary {σ τ : ℕ → U} (t : Assigned A T σ) (v : Vary (digits k) σ τ V) :
    Assigned A T τ :=
  ⟨fun i => (v.num i).trans (t.num i),fun j => (v.other _ 1 (.inl rfl)).trans (t.table j)⟩

theorem read_row {σ : ℕ → U} (t : Assigned A T σ) (rep : Represents H A T R)
    (j : Fin r) (q : OmegaY.Keys.Key k (Axis H)) (x y : Axis H) (l : x < a H)
    (low : ∀ i (z : Axis H), q i = (↑z : WithTop (Axis H)) → z < a H)
    (u v : ℕ) (ex : σ u = x.val) (ey : σ v = y.val)
    (eq : ∀ i, σ (var i) = mark H (q i)) :
    Row k j.val u v V σ ↔ R (InternalHull.Price j q) x y := by
  rw [rep j q x y l low]
  simp only [Row,record,t.num,t.table,ex,ey,eq]

#print axioms Small.all
#print axioms Small.vary
#print axioms digit_bound
end OmegaY.PTO.Gap.Thin.RowMatrix
