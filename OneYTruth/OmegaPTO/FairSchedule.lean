import OneYTruth.OmegaPTO.FairStage
import OneYTruth.OmegaPTO.TableProgram

/-! A legal public move replaces every unsuccessful request. Each time
increases width, and each fixed coded request is reconsidered cofinally. -/
namespace OmegaY.PTO.Fair
open Keys OneY.PairPTO Source
open scoped Classical
noncomputable section
variable {K r i j x y a b m n : Nat} {q t : Key K Nat}

structure Live (K r : Nat) where
  s : Stage K r
  pulse : s.Held 0 (high K Nat) 0 1

def init (K r : Nat) : Live K (r+1) where
  s := start K (r+1)
  pulse := ⟨by change 0 < 2; decide,by change 1 < 2; decide,
    by intro i z h; simp [high] at h,Nat.zero_lt_succ _,high_fits _,rfl,rfl⟩

def choose (w : Live K r) (a : Request) : w.s.Move :=
  if p : w.s.Held a.k (unpack K a.p) a.c a.u
  then ⟨a.k,_,a.c,a.u,p⟩ else ⟨0,_,0,1,w.pulse⟩

def step (w : Live K r) (a : Request) : Live K r :=
  ⟨(choose w a).result,(choose w a).keeps w.pulse⟩

def run (K r : Nat) : Nat → Live K (r+1)
  | 0 => init K r
  | m+1 => step (run K r m) (schedule m)

abbrev atTime (K r m : Nat) := (run K r m).s
abbrev event (K r m : Nat) := choose (run K r m) (schedule m)

theorem next (K r m : Nat) : atTime K r (m+1) = (event K r m).result := rfl

theorem width : StrictMono (fun m => (atTime K r m).n) :=
  strictMono_nat_of_lt_succ fun m => (event K r m).grows

theorem born (K r m : Nat) : m < (atTime K r m).n := by
  induction m with
  | zero => exact (run K r 0).pulse.1
  | succ m ih => exact Nat.succ_lt_succ ih |>.trans_le (width (Nat.lt_succ_self m))

theorem persists (l : m ≤ n) (p : (atTime K r m).Held i q x y) :
    (atTime K r n).Held i q x y := by
  induction l with
  | refl => exact p
  | step _ ih => exact (event _ _ _).keeps ih

theorem stable (l : m ≤ n) (hx : x < (atTime K r m).n) (hy : y < (atTime K r m).n) :
    (atTime K r n).Before x y ↔ (atTime K r m).Before x y := by
  induction l with
  | refl => rfl
  | step l ih =>
    have le := (width (K:=K) (r:=r)).monotone l
    exact ((event _ _ _).stable (hx.trans_le le) (hy.trans_le le)).trans ih

theorem receive (p : (atTime K r m).Held i q x y) :
    ∃ n, m ≤ n ∧ (event K r n).i = i ∧ (event K r n).q = q ∧
      (event K r n).x = x ∧ (event K r n).y = y := by
  obtain ⟨n,l,h⟩ := Source.fair ⟨i,number q,x,y⟩ m
  refine ⟨n,l,?_⟩
  simp only [event,h,choose,unpack_number,dif_pos (persists l p)]
  simp

def program (K r : Nat) : Positive.Program K (r+1) where
  graph m := ⟨(atTime K r m).n,(atTime K r m).A⟩
  cut m := (event K r m).c
  target m := (event K r m).u
  layer m := (event K r m).i
  control m := (event K r m).key
  init := rfl
  start := fun {_ _ _ _} h => h
  step m := by
    refine ⟨(event K r m).ok.2.2.2,rfl,?_⟩
    intro j v x y e
    rw [next] at e
    obtain ⟨f,t,d,l⟩ := e
    apply Positive.Consequence.weaken _ f l
    cases d with
    | retain e => exact .keep e
    | internal e h => exact .copy e h
    | endpoint e h => exact .endpoint e h

theorem continuous_play (K r : Nat) : Nonempty (program K r).Play := (program K r).plays

end
end OmegaY.PTO.Fair

#print axioms OmegaY.PTO.Fair.receive
#print axioms OmegaY.PTO.Fair.continuous_play