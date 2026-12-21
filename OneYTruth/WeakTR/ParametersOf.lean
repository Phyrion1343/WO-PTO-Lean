import OneYTruth.WeakTR.Binder

/-! Quantified reals carry membership evidence only. Obtaining a callable decoder is a separate operation. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

def numbers : SortData ℕ where
  act _ := id
  ok _ _ := True
  ident _ := rfl
  comp _ _ _ := rfl
  shift _ _ := trivial
  later _ _ := trivial
  support _ _ := rfl

structure RealName where
  get : ℕ → Value
  small : ∀ i, (get i).fee = .lit 2

namespace RealName
variable {X : RealName}

theorem eq {X Y : RealName} (h : ∀ i, X.get i = Y.get i) : X = Y := by
  have := funext h
  cases X; cases Y; simp_all

def map (f : ℕ → ℕ) (X : RealName) : RealName where
  get i := (X.get i).map f
  small i := by change (X.get i).fee.map f = _; rw [X.small]; rfl

@[simp] theorem ident (X : RealName) : X.map id = X := by
  apply eq; simp [map]
theorem compose (X : RealName) (f g) : (X.map f).map g = X.map (g ∘ f) := by
  apply eq; simp [map,Value.comp]

/-- Membership is a datum supported by the name. Its evidence remains
usable when only that earlier interval is copied to another active endpoint. -/
def Local (a : ℕ) (A : Value) : Prop :=
  ∀ {g : ℕ → ℕ}, StrictMono g → ∀ {w : World} {x}, g a ≤ x → (A.map g).Here w x →
    ∀ {v : World} {f : ℕ → ℕ} {y}, StrictMono f → f (g a) ≤ y → w.known ⊆ v.known →
      (∀ i, i < g a → Image w i v f) → (A.map (f ∘ g)).Here v y

def ok (a : ℕ) (X : RealName) : Prop := ∀ i, (X.get i).Bound a ∧ Local a (X.get i)

theorem Local.move (l : Local a A) (m : StrictMono f) : Local (f a) (A.map f) := by
  intro g t w x e h v j y b c n r
  rw [Value.comp] at h ⊢
  exact l (t.comp m) e h b c n r

theorem Local.later (l : Local a A) (m : a ≤ b) : Local b A := by
  intro g t w x e h v j y u c n r
  have d := t.monotone m
  exact l t (d.trans e) h u ((u.monotone d).trans c) n (fun i b => r i (b.trans_le d))

def sort : SortData RealName where
  act := map
  ok := ok
  ident := ident
  comp f g X := X.compose f g
  shift e h i := ⟨(e i).1.move h,Local.move (e i).2 h⟩
  later e h i := ⟨(e i).1.later h,Local.later (e i).2 h⟩
  support e h := eq (fun i => (e i).1 _ _ h)

def outside : RealName where
  get i := {
    fee := .lit 2
    give := fun _ w _ => i ∈ w.known
    move := fun m d => d.news m
    across := fun m d _ => d.news m }
  small _ := rfl

@[simp] theorem fixed (f : ℕ → ℕ) : outside.map f = outside :=
  eq fun _ => rfl

theorem present (b : ℕ) : ok b outside := by
  intro i
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro g _ w x _ d v f y _ _ h _
  exact h d

theorem knows : (outside.get i).Has w ↔ i ∈ w.known := Iff.rfl

end RealName

def unit : Value where
  fee := .lit 2
  give _ _ _ := True
  move _ _ := trivial
  across _ _ _ := trivial

def bot (P : Presentation) := program (.lit 2) (fun _ => Win P)

theorem Has.finish (h : (bot P).Has w) : Win P w := by
  obtain ⟨v,m,n,_,e⟩ := invoke h (by change 0 < 2; decide)
  exact e.back m n

theorem takeArg (c : Reserve w p (n+1) w.stop) (m : (recv P A).Fits w p)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      (A.map f).Has v → Win P v)
    (a : A.Bound w.stop)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      (recv P A).Has v → Win P v) : Win P w := by
  apply bind (q:=A.fee.up) c _ m.2.1 m.2.2 body rest
  intro f g e
  simp only [a f g e]

theorem makeFun (c : Reserve w p (n+1) w.stop) (m : (arr P A B).Fits w p)
    (a : A.Bound w.stop) (b : B.Bound w.stop)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      (A.map f).Has v → (recv P (B.map f)).Has v → Win P v)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      (arr P A B).Has v → Win P v) : Win P w := by
  apply bind (q:=(A.fee.join B.fee.up).up) c _ m.2.1 m.2.2 body rest
  intro f g e
  simp only [a f g e,b f g e]

#print axioms Has.finish
#print axioms takeArg
#print axioms makeFun

end Value

end Run

end OneY.WeakTR
