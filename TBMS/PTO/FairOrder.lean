import TBMS.PTO.FairStage

namespace TBMS.PTO.Fair
open OneY.PairPTO Source
open scoped Classical
noncomputable section
variable {L : Nat → Nat → Prop} {i j x y a b m n : Nat}

structure Live (L : Nat → Nat → Prop) where
  s : Stage L
  pulse : s.Held 0 0 1

def init (L : Nat → Nat → Prop) : Live L where
  s := start L
  pulse := ⟨by change 0 < 2; decide,by change 1 < 2; decide,rfl,rfl,rfl⟩

def choose (w : Live L) (a : Request) : w.s.Move :=
  if p : w.s.Held a.k a.c a.u
  then ⟨a.k,a.c,a.u,p⟩ else ⟨0,0,1,w.pulse⟩

def step (w : Live L) (a : Request) : Live L :=
  ⟨(choose w a).result,(choose w a).keeps w.pulse⟩

def run (L : Nat → Nat → Prop) : Nat → Live L
  | 0 => init L
  | m+1 => step (run L m) (schedule m)

abbrev atTime (L : Nat → Nat → Prop) (m : Nat) := (run L m).s
abbrev event (L : Nat → Nat → Prop) (m : Nat) := choose (run L m) (schedule m)

theorem next (L : Nat → Nat → Prop) (m : Nat) : atTime L (m+1) = (event L m).result := rfl

theorem width : StrictMono (fun m => (atTime L m).n) :=
  strictMono_nat_of_lt_succ fun m => (event L m).grows

theorem born (L : Nat → Nat → Prop) (m : Nat) : m < (atTime L m).n := by
  induction m with
  | zero => exact (run L 0).pulse.1
  | succ m ih => exact Nat.succ_lt_succ ih |>.trans_le (width (Nat.lt_succ_self m))

theorem persists (l : m ≤ n) (p : (atTime L m).Held i x y) :
    (atTime L n).Held i x y := by
  induction l with
  | refl => exact p
  | step _ ih => exact (event _ _).keeps ih

theorem stable (l : m ≤ n) (hx : x < (atTime L m).n) (hy : y < (atTime L m).n) :
    (atTime L n).Before x y ↔ (atTime L m).Before x y := by
  induction l with
  | refl => rfl
  | step l ih =>
    have le := (width (L:=L)).monotone l
    exact ((event _ _).stable (hx.trans_le le) (hy.trans_le le)).trans ih

theorem receive (p : (atTime L m).Held i x y) :
    ∃ n, m ≤ n ∧ (event L n).q = i ∧
      (event L n).x = x ∧ (event L n).y = y := by
  obtain ⟨n,l,h⟩ := Source.fair ⟨i,0,x,y⟩ m
  refine ⟨n,l,?_⟩
  simp only [event,h,choose,dif_pos (persists l p)]
  simp

def Lt (L : Nat → Nat → Prop) (x y : Nat) : Prop := ∃ m, (atTime L m).Before x y

theorem at_iff (a : x < (atTime L m).n) (b : y < (atTime L m).n) :
    Lt L x y ↔ (atTime L m).pos x < (atTime L m).pos y := by
  constructor
  · rintro ⟨n,e⟩
    rcases le_total n m with l|l
    · exact ((stable l e.1 e.2.1).mpr e).2.2
    · exact ((stable l a b).mp e).2.2
  · exact fun h => ⟨m,a,b,h⟩

theorem by_time (l : x ≤ m) : x < (atTime L m).n := l.trans_lt (born L m)

theorem lt_iff (L : Nat → Nat → Prop) (x y : Nat) :
    Lt L x y ↔ (atTime L (max x y)).pos x < (atTime L (max x y)).pos y :=
  at_iff (by_time (le_max_left _ _)) (by_time (le_max_right _ _))

theorem lt_total (L : Nat → Nat → Prop) (x y : Nat) : Lt L x y ∨ x = y ∨ Lt L y x := by
  let m := max x y
  have a : x < (atTime L m).n := by_time (le_max_left _ _)
  have b : y < (atTime L m).n := by_time (le_max_right _ _)
  rw [at_iff a b,at_iff b a]
  exact (lt_trichotomy _ _).imp_right (Or.imp_left ((atTime L m).unique a b))

theorem last_position (L : Nat → Nat → Prop) (m : Nat) :
    (atTime L m).pos 1 + 1 = (atTime L m).n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let d := event L m
    have l : d.c < (atTime L m).pos 1 := by
      have u := d.un
      have v := d.cu
      change d.u < (atTime L m).n at u
      omega
    rw [next,d.position (run L m).pulse.2.1,old_ge l.le]
    change _ = (atTime L m).n + (d.u-d.c)
    omega

def birth (x : Nat) := if x = 1 then 0 else x

theorem alive (h : birth x ≤ m) : x < (atTime L m).n := by
  by_cases l : x = 1
  · exact l.symm ▸ (run L m).pulse.2.1
  · exact by_time (show x ≤ m by simpa [birth,l] using h)


theorem last (L : Nat → Nat → Prop) (x : Nat) : x = 1 ∨ Lt L x 1 := by
  have a := born L x
  have b := (run L x).pulse.2.1
  have l := last_position L x
  have u := (atTime L x).slot a
  rcases lt_or_eq_of_le (show (atTime L x).pos x ≤ (atTime L x).pos 1 by omega) with t|t
  · exact .inr ⟨x,a,b,t⟩
  · exact .inl ((atTime L x).unique a b t)

theorem lt_trans {z : Nat} (l : Lt L x y) (r : Lt L y z) : Lt L x z := by
  let m := max (max x y) z
  have a : x < (atTime L m).n := by_time (le_trans (le_max_left _ _) (le_max_left _ _))
  have b : y < (atTime L m).n := by_time (le_trans (le_max_right _ _) (le_max_left _ _))
  have c : z < (atTime L m).n := by_time (le_max_right _ _)
  exact (at_iff a c).mpr (((at_iff a b).mp l).trans ((at_iff b c).mp r))

theorem lt_ne (l : Lt L x y) : x ≠ y := by
  intro e
  subst y
  obtain ⟨_,_,_,h⟩ := l
  exact Nat.lt_irrefl _ h

end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.receive
