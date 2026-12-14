import OneYTruth.Gap.CompEquivalent

/-!
A contract at a location x quantifies over all future instantiations of
its strict prefix. Every argument in such an instance is below x. This
strict decrease is independent of the syntactic size of a recursive
predicate. No well-foundedness is assumed for the auxiliary calculus.
-/
namespace OmegaY.PTO.Gap.Comp
open Aux Function
variable {K r m D : ℕ} {X : Type} [LinearOrder X]

def Input.opened (t : Keys K X) (a : Input K r m X) : Store K r m X :=
  ⟨fun i => if l : i < m then a.num ⟨i,l⟩ else 0,
   fun i => if l : i < m then a.real ⟨i,l⟩ else .outside,
   fun i => if l : i < K+1 then t ⟨i,l⟩ else
     if h : i-(K+1) < m then a.ord ⟨i-(K+1),h⟩ else t 0⟩

namespace Setup
variable (T : Setup K r m D X)

def Win (w : T.State) := Answer T.P w.b w.tickets

/-- Actual answer to a single call. The 'member' case is separate
because the payload is a positive witness at the new endpoint. -/
def Consume (w : T.State) (H : Bool → Tag K r m X → Prop) :
    Bool → Tag K r m X → Prop
  | false,t => H true t → T.Win w
  | true,.unit => True
  | true,.empty => T.Win w
  | true,.member n .outside => n ∈ w.tickets
  | true,.member n (.registered c p x num real ord) =>
    T.Edge (T.guard p) c w.b ∧ H true (label .outer ⟨update num x n,real,ord⟩ p)
  | true,.query j t a =>
    H false (label (.localAt j t) (Input.opened t a) (T.sig.body j)) → T.Win w
  | true,.imp M v p q => H true (label M v p) → H false (label M v q) → T.Win w
  | true,.all M v s i p => ∀ z, Live w w.b s z →
      H false (label M (put v s i z) p) → T.Win w

/-- Physical support of a label. Hidden stage coordinates precede
the allocating closure just like the ordinary free names do. -/
def Physical (w : T.State) (x : X) : Tag K r m X → Prop
  | .unit | .empty => True
  | .member _ y => y.live w x
  | .query _ t a => Present w x t ∧ Monotone t ∧
      (∀ i, (a.real i).live w x) ∧ ∀ i, a.ord i ∈ w.ord ∧ a.ord i < x
  | .imp M v p q => Mode.present w x M ∧ Prior w x v (.imp p q)
  | .all M v s i p => Mode.present w x M ∧ Prior w x v (.all s i p)

/-- Existentially forget the choice of unused slots. The tag against
which the contract is checked need only agree on free names. -/
def ClaimAt (w : T.State) (H : X → Bool → Tag K r m X → Prop)
    (d : Bool) (t : Tag K r m X) :=
  ∃ x, w.Site x ∧ T.Physical w x t ∧ T.inWorld w (T.charge w d t) ∧
    T.Edge (T.charge w d t) x w.b ∧ ∃ a, Same a t ∧ H x d a

variable [WellFoundedLT X]

def main (x : X)
    (ih : ∀ z, z < x → T.State → Bool → Tag K r m X → Prop)
    (w : T.State) (d : Bool) (t : Tag K r m X) : Prop :=
  ∀ u f, World.Future T.W w x u f →
    T.Consume u (T.ClaimAt u (fun z d a => if h : z < x then ih z h u d a else False))
      d (t.map f)

noncomputable def Good (x : X) : T.State → Bool → Tag K r m X → Prop :=
  wellFounded_lt.fix (C := fun _ => T.State → Bool → Tag K r m X → Prop) T.main x

def Holds (w : T.State) (d : Bool) (t : Tag K r m X) :=
  T.ClaimAt w (fun x => T.Good x w) d t

def data : Data K r m (Real K r m X) X T.State where
  win := T.Win
  pay n w := T.Pay w (T.ordBudget n)
  ok w v := Ready w w.b v
  name w s a := Live w w.b s a
  has w d v p := T.Holds w d (label .outer v p)

variable {T} {w u : T.State} {x c : X} {d : Bool} {t l : Tag K r m X} {f g : X → X}

theorem good_iff :
    T.Good x w d t ↔ ∀ u f, World.Future T.W w x u f →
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
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
  exact iff_of_eq (congrArg (fun H => T.Consume u H d (t.map f)) h)

theorem Good.move {z} (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) (a : World.Future T.W u (f x) z g) :
    T.Consume z (T.Holds z) d ((t.map f).map g) := by
  rw [Tag.compose]
  exact good_iff.mp h _ _ (e.later s l a)

theorem Good.transport (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) : T.Good (f x) u d (t.map f) :=
  good_iff.mpr fun _ _ a => h.move s l e a

end Setup
end OmegaY.PTO.Gap.Comp
