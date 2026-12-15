import OneYTruth.BareGap.Mirror

/-! Public, anchored and literal fees. A moving anchor always comes with an internal height witness. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}

variable {B : Base r N m} {w u v : B.State L} {c a x y : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
open World

inductive Grade (r m : ℕ) where
  | lit (j : ℕ)
  | pin (i : Fin r) (a : Dot (r+1) m)
  | top (j : ℕ)

namespace Grade
variable {p q : Grade r m}

def move (f : Dot (r+1) m → Dot (r+1) m) : Grade r m → Grade r m
  | .lit j => .lit j
  | .pin i a => .pin i (f a)
  | .top j => .top j

@[simp] theorem move_id (p : Grade r m) : p.move id = p := by cases p <;> rfl
theorem compose (p : Grade r m) : (p.move f).move g = p.move (g ∘ f) := by cases p <;> rfl

def Before : Grade r m → Grade r m → Prop
  | .lit j,.lit i => j < i
  | .lit _,_ => True
  | .pin l b,.pin i a => l < i ∨ l = i ∧ b < a
  | .pin _ _,.top _ => True
  | .top j,.top i => j < i
  | _,_ => False

def Paid (N : ℕ) (x y : Dot (r+1) m) : Grade r m → Prop
  | .lit j => j < 2 ∧ Bar 0 j x y
  | .pin i a => Bar 0 2 a x ∧ Line i.val a x y
  | .top j => j < N ∧ Bar r j x y

def In (s : Finset (Dot (r+1) m)) : Grade r m → Prop
  | .pin _ a => a ∈ s
  | _ => True

theorem Paid.lt (e : p.Paid N x y) : x < y := by
  cases p with
  | lit | top => exact e.2.lt
  | pin => exact e.2.shape.2.2

theorem Paid.trans (e : p.Paid N x y) (h : p.Paid N y c) : p.Paid N x c := by
  cases p <;> exact ⟨e.1,e.2.trans h.2⟩

theorem Paid.crossTop (e : p.Paid N x y) (h : Bar r j y c) (b : p.Before (.top j))
    (pos : 0 < r) : p.Paid N x c := by
  cases p with
  | lit k =>
    have t := h.lower pos
    obtain ⟨o,edge⟩ := e.2
    obtain ⟨n,d⟩ := t
    obtain ⟨hi,hx,hy,l,sc⟩ := edge.later (le_max_left o n)
    obtain ⟨_,_,_,hz,yc⟩ := d.later (le_max_right o n)
    have v := (stage (r+1) m (max o n)).valid.valid.layer hi
    have py := (pos_lt hy hz).mpr yc.lt
    exact ⟨e.1,e.2.trans ⟨_,hi,hy,hz,py,
      (sc.trans (v.strict ((pos_lt hx hy).mp l) (born_le _ hy)).le).trans yc.grade⟩⟩
  | pin i => exact ⟨e.1,e.2.cross (h.lower i.isLt)⟩
  | top => exact ⟨e.1,e.2.trans (h.less (Nat.le_of_lt b))⟩

theorem Paid.internal (e : p.Paid N x y) (d : Rich w c u f)
    (key : p.In (w.low c)) (hx : x ∈ w.low c) (hy : y ∈ w.low c) :
    (p.move f).Paid N (f x) (f y) := by
  have := B.room
  cases p with
  | lit => exact ⟨e.1,d.num _ _ (e.1.trans_le (by omega)) _ hx _ hy e.2⟩
  | pin => exact ⟨d.num _ _ (by omega) _ key _ hx e.1,d.line _ _ key _ hx _ hy e.2⟩
  | top => exact ⟨e.1,d.num _ _ e.1 _ hx _ hy e.2⟩

end Grade

end OmegaY.PTO.Gap.Comp.Plane
