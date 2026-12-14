import OneYTruth.Gap.Head

/-!
# Eliminating the extra arithmetic separation schema

A program test is a set of ordered pairs, with the predicate false off its
graph. Only finitely many such graph parameters occur in each translated
matrix. The codes do not assume that a sequence of graphs is a set. On
the head side the existence of these individual graphs and the numerical
laws still require an interpretation of the program language.
-/
namespace OmegaY.PTO.Gap.Thin.Delta
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function

variable {U : Type} {V : ℕ → U → U → Prop} {σ τ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}
  {x y z f : ℕ}

def Clean (x : ℕ) := x = 0 ∨ 8 ≤ x

def dbl (z x y : ℕ) : Formula :=
  .and (bel x z) (.and (bel y z)
    (.neg (bounded 6 z (.neg (alt (.eq 6 x) (.eq 6 y))))))

theorem dbl_small (a : z ≠ 6) : Matrix true (dbl z x y) :=
  .both (.mem _ _) (.both (.mem _ _) (.neg (.bd 6 z a.symm
    (.neg (.neg (.both (.neg (.eq _ _)) (.neg (.eq _ _))))))))

theorem dbl_real (a : z ≠ 6) (b : x ≠ 6) (c : y ≠ 6) :
    (dbl z x y).Real V D σ ζ ↔ Graph.Double V (σ z) (σ x) (σ y) := by
  simp (disch := omega) only [dbl,bel,bounded,Real,real_alt,Mem,Graph.Double,
    update_self,update_of_ne]
  constructor
  · rintro ⟨l,r,h⟩ t
    exact ⟨fun v => Classical.byContradiction fun n => h ⟨t,v,n⟩,
      fun e => e.elim (fun w => w.symm ▸ l) (fun w => w.symm ▸ r)⟩
  · intro h
    exact ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),
      fun ⟨t,w,n⟩ => n ((h t).mp w)⟩

def entry (f x y : ℕ) := bounded 3 f (bounded 4 3 (bounded 5 3
  ((dbl 4 x x).and ((dbl 5 x y).and (dbl 3 4 5)))))

theorem entry_small (a : Clean f) : Matrix true (entry f x y) :=
  .bd 3 f (by unfold Clean at a; omega) (.bd 4 3 (by decide) (.bd 5 3 (by decide)
    (.both (dbl_small (by decide)) (.both (dbl_small (by decide)) (dbl_small (by decide))))))

theorem entry_real (a : Clean f) (b : Clean x) (c : Clean y) :
    (entry f x y).Real V D σ ζ ↔ Graph.Entry V (σ f) (σ x) (σ y) := by
  unfold Clean at a b c
  simp (disch := omega) only [entry,bounded,bel,Real,dbl_real,update_self,update_of_ne]
  constructor
  · rintro ⟨z,m,s,_,d,_,t⟩
    exact ⟨z,m,s,d,t⟩
  · rintro ⟨z,m,s,d,l,r,h⟩
    exact ⟨z,m,s,(h _).mpr (.inl rfl),d,(h _).mpr (.inr rfl),l,r,h⟩

/-- Reserve 0 for the selected variable, 1 for ω, 2 for the result.
Variables 3 through 6 are local to the bounded graph test. -/
def slot (i x : ℕ) := if x = nv i then 0 else 2*x+8
def test (t : ℕ) := 2*t+9
theorem clean_slot (i x) : Clean (slot i x) := by unfold Clean slot; split <;> omega
theorem clean_test (t) : Clean (test t) := .inr (by unfold test; omega)
theorem inj (i) : Injective (slot i) := by
  intro x y h
  unfold slot at h
  split_ifs at h <;> omega

def matrix (i : ℕ) : Formula → Formula
  | .eq x y => .eq (slot i (nv x)) (slot i (nv y))
  | .rel t x y => entry (test t) (slot i (nv x)) (slot i (nv y))
  | .mem x A => bel (slot i (nv x)) (slot i (sv A))
  | .neg p => .neg (matrix i p)
  | .and p q => .and (matrix i p) (matrix i q)
  | .ex x p => bounded (slot i (nv x)) 1 (matrix i p)
  | .exSet _ _ => .eq 0 0

theorem small (i p) : Matrix true (matrix i p) := by
  induction p with
  | eq => exact .eq _ _
  | rel => exact entry_small (clean_test _)
  | mem => exact .mem _ _
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .both ih jh
  | ex x p ih => exact .bd _ _ (by unfold slot; split <;> omega) ih
  | exSet => exact .eq _ _

theorem fresh (i p) : ¬ (matrix i p).free false 2 := by
  have a (x) : 2 ≠ slot i x := by unfold slot; split <;> omega
  have b (t) : 2 ≠ test t := by unfold test; omega
  induction p <;> simp_all [matrix,entry,dbl,free,bounded,bel,alt]


structure Graphs (V : ℕ → U → U → Prop) where
  head : HeadData V
  graph : ℕ → U
  spec : ∀ t x y, V (2*t+2) x y ↔ Graph.Entry V (graph t) x y

variable {i : ℕ} {G : Graphs V}

structure Fits (G : Graphs V) (i : ℕ) (σ τ : ℕ → U) : Prop where
  one : τ 1 = G.head.omega
  relations : ∀ t, τ (test t) = G.graph t
  vars : ∀ x, τ (slot i x) = σ x

theorem Fits.step (h : Fits G i σ τ) (x : ℕ) (u : U) :
    Fits G i (update σ x u) (update τ (slot i x) u) := by
  constructor
  · rw [update_of_ne (show 1 ≠ slot i x by unfold slot; split <;> omega),h.one]
  · intro t
    rw [update_of_ne (show test t ≠ slot i x by unfold test slot; split <;> omega),h.relations]
  · intro y
    by_cases e : y = x
    · subst y; simp
    rw [update_of_ne (show slot i y ≠ slot i x from fun h => e (inj i h)),update_of_ne e,h.vars]

def pack (G : Graphs V) (σ : ℕ → U) (j : ℕ) : U :=
  if j = 1 then G.head.omega else
    if j % 2 = 1 then G.graph ((j-9)/2) else σ ((j-8)/2)

theorem fits (G : Graphs V) (i : ℕ) (σ : ℕ → U) (u : U) :
    Fits G i (update σ (nv i) u) (update (pack G σ) 0 u) := by
  constructor
  · simp [pack]
  · intro t
    simp (disch := omega) only [pack,test,update_of_ne,if_neg,if_pos,show (2*t+9-9)/2 = t by omega]
  · intro x
    by_cases e : x = nv i
    · simp [slot,e]
    simp (disch := omega) only [slot,pack,update_of_ne,if_neg e,if_neg,show (2*x+8-8)/2 = x by omega]

theorem correct {p : Formula} (ar : p.arith) (h : Fits G i σ τ) :
    (matrix i p).Real V D τ ζ ↔ (body p).Real V D σ ζ := by
  induction p generalizing σ τ with
  | eq | mem => simp only [matrix,body,bel,Real,h.vars]
  | rel t x y =>
    rw [matrix,entry_real (clean_test _) (clean_slot _ _) (clean_slot _ _),body,Real,
      h.relations,h.vars,h.vars,G.spec]
  | neg _ ih => exact not_congr (ih ar h)
  | and _ _ ih jh => exact and_congr (ih ar.1 h) (jh ar.2 h)
  | ex x p ih =>
    rw [matrix,bounded,body,Real,Real]
    refine exists_congr fun u => and_congr ?_ (ih ar (h.step _ _))
    rw [bel,Real,number,Real,update_self,update_self,
      update_of_ne (show 1 ≠ slot i (nv x) by unfold slot; split <;> omega),h.one]
    exact (G.head.numbers _).symm
  | exSet => exact ar.elim

theorem Graphs.sep (G : Graphs V) (i : ℕ) {p : Formula} (ar : p.arith) :
    Valid V (fun _ => True) (sepAx i p) := by
  intro σ ζ ok
  have ax := G.head.base _ (.sep (small i p) (fresh i p)) (pack G σ) ζ ok
  obtain ⟨y,hy⟩ := (real_select (fresh i p)).mp ax
  refine ⟨y,(real_all _ _).mpr fun x => ?_⟩
  have ord : nv i ≠ 0 := by unfold nv; omega
  have upd : (body p).Real V (fun _ => True) (update (update σ 0 y) (nv i) x) ζ ↔
      (body p).Real V (fun _ => True) (update σ (nv i) x) ζ := by
    rw [update_comm ord.symm]
    exact real_update (syntactic p ar) _
  have eq := hy x
  rw [correct ar (fits G i σ x),show pack G σ 1 = G.head.omega by simp [pack],
    ← G.head.numbers] at eq
  simp only [Real,real_imp,number,update_self,update_of_ne ord.symm,upd]
  exact ⟨eq.mp,eq.mpr⟩

theorem Graphs.frame (G : Graphs V)
    (lt : ∀ x y : Num V, Mem V x.val y.val ↔ Tests V lessIndex x y)
    (laws : ∀ p ∈ paBase, Valid (Tests V) (Reals V) p) : Frame V (fun _ => True) := by
  obtain ⟨z,hz,emp⟩ := G.head.least.1.1
  have num := (G.head.numbers z).mpr hz
  have sorts : InhabitedSorts V :=
    ⟨⟨z,num⟩,z,fun x hx => (emp x hx).elim⟩
  refine ⟨⟨fun _ => False,trivial⟩,fun p hp => ?_⟩
  cases hp with
  | empty => exact G.head.base _ .empty
  | reg => exact G.head.base _ .reg
  | num =>
    intro σ ζ _
    exact ⟨z,by simpa only [number,Real,update_self,NatObj] using num⟩
  | sep i ar => exact G.sep i ar
  | laws h => exact (valid_iff ⟨fun _ => False,trivial⟩ sorts _).mpr (laws _ h)
  | less =>
    intro σ ζ _
    simp only [lessAx,real_imp,Real,number]
    intro e
    have r := lt ⟨_,e.1⟩ ⟨_,e.2⟩
    exact ⟨r.mp,r.mpr⟩

#print axioms correct
#print axioms Graphs.sep
#print axioms Graphs.frame

end OmegaY.PTO.Gap.Thin.Delta
