import OneYTruth.Gap.HeadTest

/-!
# Projection graphs and mixed induction

The head can be used as a bound in a pure formula of the ambient
structure. With the projection graphs, any head-definable relation on
two numbers is a real in the reduct. Ordinary arithmetic comprehension
can then compare this relation with the value of a numerical program.
This gives a converse to the construction of the two projections.
-/
namespace OmegaY.PTO.Gap.Thin.HeadTest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct Enumeration OldInduction EdgeCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {A : Raw (Tests V)} {p : Formula}

def check (p : Formula) :=
  bounded 8 1 (.and (Delta.entry 14 9 0)
    (.and (Delta.entry 15 9 8) (form p)))

/-- Use 9 for the input pair and 0 for the selected number, so the
selected number must be copied to 9 before binding its left part. -/
def scan (p : Formula) := bounded 9 1
  (.and (.eq 9 0) (bounded 0 1 (check p)))

theorem scan_small (p : Formula) : Matrix true (scan p) :=
  .bd _ _ (by decide) (.both (.eq _ _) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Delta.entry_small (.inr (by decide)))
      (.both (Delta.entry_small (.inr (by decide))) (small p))))))

theorem scan_fresh (p : Formula) : ¬(scan p).free false 2 := by
  simp [scan,check,bounded,bel,free,Delta.entry,Delta.dbl,alt,fresh]

def init (H : HeadData V) (P : Projections V) (σ : ℕ → Old V) :=
  env H P (update (fun i => (σ (i-16)).val) 13 H.carrier)

def args (τ : ℕ → U) (x y : Num V) := update (update τ 0 x.val) 8 y.val

theorem aligned (H : HeadData V) (P : Projections V) (σ : ℕ → Old V)
    (z x y : Num V) :
    Fits H (update (update σ 0 (OldInduction.old H x)) 1 (OldInduction.old H y))
      (args (update (update (init H P σ) 0 z.val) 9 z.val) x y) := by
  constructor
  · simp [args,init,EdgeCode.env]
  intro i
  by_cases b : i = 0
  · subst i; simp [args,slot,OldInduction.old]
  by_cases c : i = 1
  · subst i; simp [args,slot,OldInduction.old]
  simp (disch := omega) only [args,init,slot,EdgeCode.env,if_neg b,if_neg c,update_of_ne,
    Nat.add_sub_cancel]

theorem head_binary (H : HeadData V) (P : Projections V) (A : Raw (Tests V))
    (m : Matrix false p) (σ : ℕ → Old V) :
    ∃ l, RealObj V l ∧ ∀ x y : Num V, Reduct.read V l (A.pair x y) ↔
      p.Real (part V) (fun _ => True) (update (update σ 0 (OldInduction.old H x)) 1 (OldInduction.old H y))
        (fun _ _ => False) := by
  obtain ⟨l,h⟩ := separate H _ (scan_small p) (scan_fresh p) (init H P σ)
  have w : init H P σ 1 = H.omega := by simp [init,EdgeCode.env]
  rw [w] at h
  refine ⟨l,fun t b => (H.numbers _).mpr ((h _).mp b).1,fun x y => ?_⟩
  let z := A.pair x y
  refine (h z.val).trans ((and_iff_right ((H.numbers _).mp z.property)).trans ?_)
  refine Iff.trans ?_ (correct m (aligned H P σ z x y))
  change Sat V (scan p) (update (init H P σ) 0 z.val) ↔ _
  unfold scan check
  rw [num_ex H _ (by simp [w]) _ (by decide)]
  change (∃ i : Num V, i.val = z.val ∧ Sat V (bounded 0 1 (bounded 8 1 (.and (Delta.entry 14 9 0) (.and (Delta.entry 15 9 8) (form p))))) (update (update (init H P σ) 0 z.val) 9 i.val)) ↔ _
  have eq (i : Num V) : i.val = z.val ↔ i = z := Subtype.val_inj
  simp only [eq,exists_eq_left]
  simp (disch := first | decide | simp [w]) only [num_ex H]
  have left : init H P σ 14 = P.l := by simp [init,EdgeCode.env]
  have right : init H P σ 15 = P.r := by simp [init,EdgeCode.env]
  simp (disch := first | decide | unfold Delta.Clean; omega) only [Sat,Real,Delta.entry_real,
    update_self,update_of_ne,left,right,P.left,P.right,A.fst_graph,A.snd_graph,
    z,A.left_pair,A.right_pair,args]
  constructor
  · rintro ⟨a,b,rfl,rfl,t⟩
    exact t
  exact fun t => ⟨x,y,rfl,rfl,t⟩

def evaluate (t : ℕ) : Formula :=
  .ex 2 (.ex 3 (.ex 4 (.and (.rel Raw.fstIndex 2 1) (.and (.rel Raw.sndIndex 2 0)
    (.and (.rel t 2 3) (.and (.rel Raw.fstIndex 4 0)
      (.and (.rel Raw.sndIndex 4 3) (.mem 4 0))))))))

theorem compose (F : Frame V (fun _ => True)) (A : Raw (Tests V))
    (l : U) (hl : RealObj V l) (a : Num V) (t : ℕ) (f : Num V → Num V)
    (e : ∀ i j, Tests V t (A.pair a i) j ↔ f i = j) :
    Reals V (fun i => Reduct.read V l (A.pair i (f i))) := by
  have ar : (evaluate t).arith := by simp [evaluate,arith]
  have s := F.separate ar 0 (fun _ => a) (fun _ => Reduct.read V l) (fun _ => ⟨l,hl,rfl⟩)
  have test (i : Num V) :
      (evaluate t).Real (Tests V) (Reals V) (update (fun _ => a) 0 i)
        (fun _ => Reduct.read V l) ↔ Reduct.read V l (A.pair i (f i)) := by
    simp (disch := decide) only [evaluate,Real,update_self,update_of_ne,A.fst_graph,A.snd_graph]
    constructor
    · rintro ⟨u,v,b,l₁,r₁,g,l₂,r₂,k⟩
      have ueq : A.pair a i = u := by rw [l₁,r₁,A.pair_unpair]
      subst u
      obtain rfl := (e _ _).mp g
      have beq : A.pair i (f i) = b := by rw [r₂,l₂,A.pair_unpair]
      rwa [beq]
    exact fun h => ⟨A.pair a i,f i,A.pair i (f i),(A.left_pair _ _).symm,
      (A.right_pair _ _).symm,(e _ _).mpr rfl,(A.left_pair _ _).symm,(A.right_pair _ _).symm,h⟩
  rwa [show (fun i => (evaluate t).Real (Tests V) (Reals V) (update (fun _ => a) 0 i)
    (fun _ => Reduct.read V l)) = _ from funext fun i => propext (test i)] at s

theorem mixed (H : HeadData V) (F : Frame V (fun _ => True)) (P : Projections V)
    (h : letI := numOrder H; KeyDecode.Numbers A) : NatPlus.Mixed H A := by
  letI := numOrder H
  rintro f ⟨a,t,e⟩ p m σ X spec base step
  obtain ⟨l,b,c⟩ := head_binary H P A m σ
  have d := compose F A l b a t f e
  have eq : (fun i => Reduct.read V l (A.pair i (f i))) = (fun i => X i (f i)) :=
    funext fun i => propext ((c _ _).trans (spec i _))
  rw [eq] at d
  apply F.induction _ d
  intro i prev
  rcases h.pred i with rfl|⟨j,rfl⟩
  · exact base
  exact step j (prev _ ((h.agree _ _).mpr (h.step j)))

theorem mixed_iff (H : HeadData V) (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) :
    NatPlus.Mixed H A ↔ Nonempty (Projections V) := by
  letI := numOrder H
  exact ⟨EdgeCode.projections F A h.zero h.succ law,fun ⟨P⟩ => mixed H F P h⟩

#print axioms head_binary
#print axioms compose
#print axioms mixed_iff
end OmegaY.PTO.Gap.Thin.HeadTest
