import OneYTruth.WeakTR.Arrow

/-! Quantification over actual arguments. The bound argument is supplied by the caller in its current word. -/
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

structure SortData (X : Type) where
  act : (ℕ → ℕ) → X → X
  ok : ℕ → X → Prop
  ident : ∀ x, act id x = x
  comp : ∀ f g x, act g (act f x) = act (g ∘ f) x
  shift : ∀ {a x f}, ok a x → StrictMono f → ok (f a) (act f x)
  later : ∀ {a b x}, ok a x → a ≤ b → ok b x
  support : ∀ {a x f g}, ok a x → Prior a f g → act f x = act g x

variable {X : Type} {D : SortData X}

/-- The argument comes with its own name, while the first map acts
only on the captures. Its substitution law is required for *all* maps. -/
structure Family (D : SortData X) where
  fee : Price
  body : (ℕ → ℕ) → X → Value
  grade : ∀ f x, (body f x).fee = fee.map f
  subst : ∀ f g x, (body f x).map g = body (g ∘ f) (D.act g x)

variable {F : Family D}

def Family.map (F : Family D) (f : ℕ → ℕ) : Family D where
  fee := F.fee.map f
  body g := F.body (g ∘ f)
  grade _g x := (F.grade _ x).trans (Price.compose _ _ _).symm
  subst _g h x := F.subst _ h x

def Family.Bound (a : ℕ) (F : Family D) :=
  (∀ f g, Prior a f g → F.fee.map f = F.fee.map g) ∧
    ∀ f g, Prior a f g → F.body f = F.body g

theorem Family.inst (h : F.Bound a) {x : X} (e : D.ok a x) :
    (F.body id x).Bound a := by
  intro f g m
  rw [F.subst,F.subst,D.support e m]
  exact congrFun (h.2 f g m) _

def universal (P : Presentation) (F : Family D) :=
  program F.fee.up.up (fun f w =>
    ∀ x, D.ok w.stop x → (recv P (F.body f x)).Has w → Win P w)

theorem universal_map (P : Presentation) (F : Family D) (f : ℕ → ℕ) :
    (universal P F).map f = universal P (F.map f) := by
  unfold universal
  rw [program_map]
  rfl

theorem Family.closed (h : F.Bound a) (P : Presentation) : (universal P F).Bound a := by
  apply read_program
  · intro f g e
    simp only [h.2 f g e]
  intro f g e
  simp only [Price.map,h.1 _ _ e]

theorem Has.inst (h : (universal P F).Has w) {x : X} (e : D.ok w.stop x)
    (l : (recv P (F.body id x)).Has w) : Win P w := by
  obtain ⟨v,a,t,k,r⟩ := invoke h (Nat.succ_pos _)
  apply Win.back _ a t
  exact r x (D.later e k.later) (l.cross k (by
    rw [recv_fee,F.grade,Price.ident]; exact Nat.lt_succ_self _))

/-- The receiver type is abstracted over the argument that will
actually be selected in the future word. -/
theorem bind_all (c : Reserve w p (n+1) w.stop) (d : F.Bound w.stop)
    (m : F.fee.At w.word w.stop) (l : F.fee.up.up.cost w.word < p.cost w.word)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      ∀ x, D.ok v.stop x → (recv P (F.body f x)).Has v → Win P v)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      (universal P F).Has v → Win P v) : Win P w := by
  apply bind (q:=F.fee.up.up) c _ m l body rest
  intro f g e
  simp only [d.2 _ _ e]

#print axioms Has.inst
#print axioms bind_all

end Value

end Run

end OneY.WeakTR
