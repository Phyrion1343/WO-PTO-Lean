import OneYTruth.BareGap.Fee

/-! A positive recursive query requires a fully linked position. A continuation there is tested exactly when that position is enabled. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

variable (T)
def Win (w : T.State) := Answer T.P w.b w.tickets

/-- Actual answer to a single call. The 'member' case is separate
because the payload is a positive witness at the new endpoint. -/
def Consume (w : T.State) (H : Bool → Tag 0 r 3 (Dot (r+1) m) → Prop) :
    Bool → Tag 0 r 3 (Dot (r+1) m) → Prop
  | false,t => H true t → T.Win w
  | true,.unit => True
  | true,.empty => T.Win w
  | true,.member n .outside => n ∈ w.tickets
  | true,.member n (.registered c p x num real ord) =>
    (Grade.top (guard p)).Paid (cap D+4) c w.b ∧ H true (label .outer ⟨update num x n,real,ord⟩ p)
  | true,.query j t a =>
    H false (label (.localAt j t) (Input.opened t a) (T.sig.body j)) → T.Win w
  | true,.imp M v p q => H true (label M v p) → H false (label M v q) → T.Win w
  | true,.all M v s i p => ∀ z, Live w w.b s z →
      H false (label M (put v s i z) p) → T.Win w

/-- Physical support of a label. Hidden stage coordinates precede
the allocating closure just like the ordinary free names do. -/
def Physical (w : T.State) (x : (Dot (r+1) m)) : Tag 0 r 3 (Dot (r+1) m) → Prop
  | .unit | .empty => True
  | .member _ y => y.live w x
  | .query _ t a => Present w x t ∧ Monotone t ∧
      (∀ i, (a.real i).live w x) ∧ ∀ i, a.ord i ∈ w.ord ∧ a.ord i < x
  | .imp M v p q => Mode.present w x M ∧ Prior w x v (.imp p q)
  | .all M v s i p => Mode.present w x M ∧ Prior w x v (.all s i p)


def Enabled (w : T.State) : Tag 0 r 3 (Dot (r+1) m) → Prop
  | .query j a _ => Armed w j (a 0) w.b
  | _ => True

def Registered (w : T.State) : Tag 0 r 3 (Dot (r+1) m) → Prop
  | .query _ a _ => a 0 ∈ w.ord
  | _ => True

def ClaimAt (w : T.State)
    (H : Dot (r+1) m → Bool → Tag 0 r 3 (Dot (r+1) m) → Prop)
    (d : Bool) (t : Tag 0 r 3 (Dot (r+1) m)) :=
  level t ≤ D ∧ T.Registered w t ∧ (d = true → T.Enabled w t) ∧
    (T.Enabled w t → ∃ x, w.Site x ∧ T.Physical w x t ∧
      (fee w d t).Paid (cap D+4) x w.b ∧ ∃ a, Same a t ∧ H x d a)

variable [WellFoundedLT (Dot (r+1) m)]
def main (x : (Dot (r+1) m))
    (ih : ∀ z, z < x → T.State → Bool → Tag 0 r 3 (Dot (r+1) m) → Prop)
    (w : T.State) (d : Bool) (t : Tag 0 r 3 (Dot (r+1) m)) : Prop :=
  ∀ u f, View w x u f →
    T.Consume u (T.ClaimAt u (fun z d a => if h : z < x then ih z h u d a else False))
      d (t.map f)

noncomputable def Good (x : (Dot (r+1) m)) : T.State → Bool → Tag 0 r 3 (Dot (r+1) m) → Prop :=
  wellFounded_lt.fix (C := fun _ => T.State → Bool → Tag 0 r 3 (Dot (r+1) m) → Prop) T.main x

def Holds (w : T.State) (d : Bool) (t : Tag 0 r 3 (Dot (r+1) m)) :=
  T.ClaimAt w (fun x => T.Good x w) d t

def data : Data 0 r 3 (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) T.State where
  win := T.Win
  pay n w := Budget w (cap D + 1) n
  ok w v := Ready w w.b v
  name w s a := Live w w.b s a
  has w d v p := T.Holds w d (label .outer v p)

variable {T}
theorem good_iff :
    T.Good x w d t ↔ ∀ u f, View w x u f →
      T.Consume u (T.Holds u) d (t.map f) := by
  unfold Good
  rw [WellFounded.fix_eq]
  unfold main
  apply forall_congr'
  intro u
  apply forall_congr'
  intro f
  apply forall_congr'
  intro e
  have h : T.ClaimAt u (fun z d a => if h : z < x then (fun _ : z < x => T.Good z u d a) h else False) =
      T.Holds u := by
    funext d a
    apply propext
    constructor
    · rintro ⟨l,y,j,a⟩
      refine ⟨l,y,j,fun o => ?_⟩
      obtain ⟨z,site,h,r,b,k,t'⟩ := a o
      exact ⟨z,site,h,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
    · rintro ⟨l,y,j,a⟩
      refine ⟨l,y,j,fun o => ?_⟩
      obtain ⟨z,site,h,r,b,k,t'⟩ := a o
      exact ⟨z,site,h,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
  exact iff_of_eq (congrArg (fun H => T.Consume u H d (t.map f)) h)

theorem Good.move {z} (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : Rich w c u f) (a : View u (f x) z g) :
    T.Consume z (T.Holds z) d ((t.map f).map g) := by
  rw [Tag.compose]
  exact good_iff.mp h _ _ (e.later s l a)

theorem Good.transport (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : Rich w c u f) : T.Good (f x) u d (t.map f) :=
  good_iff.mpr fun _ _ a => h.move s l e a




theorem height (h : T.data.has w d v p) : p.shape.depth ≤ D := by
  have l := h.1
  rwa [label_level] at l

end Kit

end OmegaY.PTO.Gap.Comp.Plane
