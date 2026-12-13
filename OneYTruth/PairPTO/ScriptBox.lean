import OneYTruth.PairPTO.Scripts
import OneYTruth.PairPTO.Primrec

/-!
# Finite execution of geometric scripts

One stores only entries with i < s and x ≤ y < n at each state.
The proof of equivalence below is for arbitrary input scores. In
particular the finite interpreter cannot accidentally reject or add
a path by replacing unobserved parts of the tables by zero.
-/
namespace OneY.PairPTO.Scripts

open Sparse.Code (tab tab_congr tab_get)

abbrev Box := Nat × List (List (List Nat))

def pack (s : Nat) (a : State) : Box :=
  (a.1,tab s fun i => tab a.1 fun x => tab a.1 fun y => if x ≤ y then a.2 i x y else 0)

def read (b : Box) : State :=
  (b.1,fun i x y => (((b.2.getD i []).getD x []).getD y 0))

def fireB (s : Nat) (q : Cmd) (z : Option Box) : Option Box :=
  z.bind fun b => if legal s q (read b) then some (pack s (advance q (read b))) else none

def runB (s : Nat) (p : List Cmd) (z : Option Box) : Option Box :=
  p.foldr (fireB s) z

def cutB (s m : Nat) (z : Option Box) : Option Box :=
  z.bind fun b => if m < b.1 then some (pack s (m,(read b).2)) else none

def finishB (s : Nat) (a : Nat) (z : Option Box) : Option Box :=
  (Encodable.decode (α := Program) a).bind fun p => cutB s p.2 (runB s p.1 z)

def evalB (s : Nat) (p : List Nat) (z : Option Box) : Option Box :=
  p.foldl (fun w a => finishB s a w) z

variable {s i n c u k j x y : Nat} {D : Scores} {q : Cmd}

theorem pack_congr {E : Scores}
    (h : ∀ i x y, i < s → x ≤ y → y < n → D i x y = E i x y) :
    pack s (n,D) = pack s (n,E) := by
  unfold pack
  refine congrArg (fun l => (n,l)) ?_
  refine tab_congr fun i hi => tab_congr fun x _ => tab_congr fun y hy => ?_
  by_cases l : x ≤ y
  · simp only [if_pos l,h i x y hi l hy]
  · simp only [if_neg l]

theorem read_pack (hi : i < s) (hx : x ≤ y) (hy : y < n) :
    (read (pack s (n,D))).2 i x y = D i x y := by
  simp only [read,pack,tab_get hi,tab_get (Nat.lt_of_le_of_lt hx hy),tab_get hy,if_pos hx]

theorem legal_pack :
    legal s q (read (pack s (n,D))) ↔ legal s q (n,D) := by
  constructor
  · rintro ⟨hcu,hu,hk,pay⟩
    change q.2.1 < n at hu
    rw [read_pack hk (Nat.le_of_lt hcu) hu] at pay
    exact ⟨hcu,hu,hk,pay⟩
  · rintro ⟨hcu,hu,hk,pay⟩
    exact ⟨hcu,hu,hk,by rw [read_pack hk (Nat.le_of_lt hcu) hu]; exact pay⟩

theorem update_pack (hi : i < s) (hcu : c < u) (hu : u < n) (hcx : c ≤ x)
    (hxy : x ≤ y) (hy : y < n) :
    Score.updated ((read (pack s (n,D))).2 i) c u k i x y = Score.updated (D i) c u k i x y := by
  simp only [Score.updated, Score.branch, read_pack hi (Nat.le_refl c) (Nat.lt_trans hcu hu),
      read_pack hi hcx (Nat.lt_of_le_of_lt hxy hy), read_pack hi hxy hy,
      read_pack hi (Nat.le_refl u) hu]
  congr 1

theorem copy_pack (hi : i < s) (hcu : c < u) (hu : u < n) (hxy : x ≤ y)
    (hy : y < n+(u-c)) :
    Scores.copy (read (pack s (n,D))).2 c u k j i x y = Scores.copy D c u k j i x y := by
  unfold Scores.copy Score.copy
  by_cases hyu : y < u
  · rw [if_pos hyu,if_pos hyu,read_pack hi hxy (Nat.lt_trans hyu hu)]
  rw [if_neg hyu,if_neg hyu]
  have hy' : y - (u-c) < n := by omega
  have cy : c ≤ y - (u-c) := by omega
  by_cases hxc : x < c
  · rw [if_pos hxc,if_pos hxc,read_pack hi (by omega : x ≤ y-(u-c)) hy']
  rw [if_neg hxc,if_neg hxc]
  by_cases hxu : x < u
  · rw [if_pos hxu,if_pos hxu]
    unfold Score.seam Score.cap
    rw [read_pack hi (Nat.le_refl u) hu,read_pack hi (Nat.le_of_lt hxu) hu,
        update_pack hi hcu hu (Nat.le_refl c) cy hy']
  rw [if_neg hxu,if_neg hxu]
  exact update_pack hi hcu hu (by omega) (by omega) hy'

theorem fireB_pack (s : Nat) (q : Cmd) (z : Option State) :
    fireB s q (z.map (pack s)) = (fire s q z).map (pack s) := by
  rcases z with _ | ⟨n,D⟩
  · rfl
  simp only [fireB,fire,Option.map_some,Option.bind_some]
  by_cases h : legal s q (n,D)
  · rw [if_pos (legal_pack.mpr h),if_pos h,Option.map_some]
    apply congrArg some
    exact pack_congr fun _ _ _ hi hxy hy => copy_pack hi h.1 h.2.1 hxy hy
  · rw [if_neg (fun g => h (legal_pack.mp g)),if_neg h]
    rfl

theorem runB_pack (s : Nat) (p : List Cmd) (z : Option State) :
    runB s p (z.map (pack s)) = (run s p z).map (pack s) := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change fireB s q (runB s p (z.map (pack s))) = (fire s q (run s p z)).map (pack s)
    rw [ih,fireB_pack]

theorem cutB_pack (s m : Nat) (z : Option State) :
    cutB s m (z.map (pack s)) = (cut m z).map (pack s) := by
  rcases z with _ | ⟨n,D⟩
  · rfl
  simp only [cutB,cut,Option.map_some,Option.bind_some]
  change (if m < n then some (pack s (m,(read (pack s (n,D))).2)) else none) = _
  by_cases h : m < n
  · rw [if_pos h,if_pos h,Option.map_some]
    exact congrArg some (pack_congr fun _ _ _ hi hxy hy => read_pack hi hxy (Nat.lt_trans hy h))
  · rw [if_neg h,if_neg h]
    rfl

theorem finishB_pack (s a : Nat) (z : Option State) :
    finishB s a (z.map (pack s)) = (finish s a z).map (pack s) := by
  unfold finishB finish
  cases Encodable.decode (α := Program) a with
  | none => rfl
  | some p => simp only [Option.bind_some,runB_pack,cutB_pack]

theorem evalB_pack (s : Nat) (p : List Nat) (z : Option State) :
    evalB s p (z.map (pack s)) = (eval s p z).map (pack s) := by
  induction p generalizing z with
  | nil => rfl
  | cons i p ih =>
    change evalB s p (finishB s i (z.map (pack s))) = (eval s p (finish s i z)).map (pack s)
    rw [finishB_pack,ih]

end OneY.PairPTO.Scripts
