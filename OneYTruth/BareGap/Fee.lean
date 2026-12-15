import OneYTruth.BareGap.Grant

/-! Prices for the one-coordinate recurrence. The final two slots pay the two polarities of a call. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}

def cap (D : ℕ) := 4*D+5
def span (D : ℕ) := 4*D+10

structure Kit (D r m : ℕ) where
  B : Base r (cap D+4) m
  sig : Signature 0 r 3
  depth : ∀ i, (sig.body i).shape.depth ≤ D
  space : 50 ≤ D
  pos : 0 < r
  P : ℕ → ℕ → Prop

abbrev Kit.State (T : Kit D r m) := T.B.State (span D)

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

def level : Tag 0 r 3 (Dot (r+1) m) → ℕ
  | .imp _ _ p q => max p.shape.depth q.shape.depth + 1
  | .all _ _ _ _ p => p.shape.depth + 1
  | _ => 0

def tick (d : Bool) := if d then 0 else 1
def guard (p : F 0 r 3) := 4*p.shape.depth + 2
def index (D n : ℕ) (d : Bool) : Fin (span D+1) :=
  ⟨min (4*n+tick d+3) (span D),Nat.lt_succ_of_le (min_le_right ..)⟩

def gate (D : ℕ) (d : Bool) : Fin (span D+1) :=
  if d then ⟨span D-1,by omega⟩ else Fin.last _

def rate (w : T.State) (d : Bool) (n : ℕ) : Mode 0 r (Dot (r+1) m) → Grade r m
  | .outer => .top (4*n+tick d)
  | .localAt i a => .pin i (w.slot (a 0) (index D n d))

def fee (w : T.State) (d : Bool) : Tag 0 r 3 (Dot (r+1) m) → Grade r m
  | .query i a _ => .pin i (w.slot (a 0) (gate D d))
  | .imp M _ p q => rate w d (max p.shape.depth q.shape.depth + 1) M
  | .all M _ _ _ p => rate w d (p.shape.depth + 1) M
  | _ => .lit (tick d)

theorem level_map : level (t.map f) = level t := by cases t <;> rfl
theorem level_eq (h : Same t t') : level t = level t' := by cases h <;> rfl
theorem fee_eq (h : Same t t') : fee w d t = fee w d t' := by cases h <;> rfl

theorem label_level (M : Mode 0 r (Dot (r+1) m)) (v : Store 0 r 3 (Dot (r+1) m))
    (p : F 0 r 3) : level (label M v p) = p.shape.depth := by
  cases p with
  | all | imp => rfl
  | atom a =>
    cases a with
    | bot | mem => rfl
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> rfl

theorem public_lt (w : T.State) (d : Bool) (v : Store 0 r 3 (Dot (r+1) m)) (p : F 0 r 3) :
    (fee w d (label .outer v p)).Before (.top (guard p)) := by
  cases p with
  | all | imp => cases d <;> simp [label,fee,rate,Grade.Before,guard,tick,F.shape,Prices.Form.depth]
  | atom a =>
    cases a with
    | bot | mem => trivial
    | _ => simp only [label,evalAtom,Tag.bit]; split <;> trivial

theorem fee_bound (w : T.State) (d : Bool) (sz : level t ≤ D) (b : cap D ≤ j) :
    (fee w d t).Before (.top (j-1)) := by
  have h : tick d ≤ 1 := by cases d <;> decide
  unfold cap at b
  cases t with
  | imp M | all M =>
    cases M with
    | localAt => trivial
    | outer => simp only [fee,rate,Grade.Before,level] at *; omega
  | _ => trivial

end OmegaY.PTO.Gap.Comp.Plane
