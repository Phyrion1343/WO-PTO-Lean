import OneYTruth.WeakTR.Rates

/-! Actual calls and allocations for a recursive atom. -/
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

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

open Source.Book

variable {Z W : ClassName}

theorem sendLeaf (d : (leafValue P k φ σ a i X).Has w) (t : Tier w a)
    (u : Child P k (Diagram.read σ) i w c a w.stop)
    (h : (recv P (piece P k φ σ c i X)).Has w) (g : widthOf φ ≤ k) :
    Win P w := by
  rw [leaf_program] at d
  obtain ⟨v,p,z,m,o⟩ := invoke d (Nat.succ_pos _)
  simp only [demand,Store.ident,RealName.ident,id_eq] at o
  have e := (u.active.tier.piece_cost P k φ σ i X g).2
  have l := u.height
  apply Win.back _ p z
  exact (bank_iff.mp o) c
    (u.cross m t.reach.lt (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans l)))
    (h.cross m (by change _ < ht w.word a + 1; omega))

theorem storeLeaf (e : ready w.stop σ) (u : X.ok w.stop) (t : Tier w a)
    (r : Reserve w p (n+1) w.stop) (l : ht w.word a+1 < p.cost w.word)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      ∀ c, Child P k (Diagram.read (lift f σ)) i v c (f a) v.stop →
      (recv P (piece P k φ (lift f σ) c i (X.map f))).Has v → Win P v)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      (leafValue P k φ σ a i X).Has v → Win P v) : Win P w := by
  apply bind (K:=demand (bank P k φ) σ a i X) (q:=(Price.rent a).up) r _ t.reach l
  · intro v f m z
    exact bank_iff.mpr (body v f m z)
  · intro v g c₁ d
    apply rest v g c₁
    rwa [leaf_program]
  intro f g s
  funext v₀
  simp only [demand,e.agree s,s _ t.reach.lt,show X.map f = X.map g from
    RealName.sort.support u s]

def Side (P : Presentation) (k : ℕ) (E : Diagram) (i : ℕ) (w : World) (a b : ℕ) :=
  Gate P k E i w a w.stop ∨ full w.word b a

structure CompareAt (P : Presentation) (k : ℕ) (σ : Store) (i : ℕ)
    (w : World) (a b : ℕ) : Prop where
  left : Tier w a
  right : Tier w b
  ready : Store.ready w.stop σ
  source : Side P k (Diagram.read σ) i w a b
  target : Side P k (Diagram.read σ) i w b a

namespace CompareAt
variable (cp : CompareAt P k σ i w a b)
include cp

theorem swap : CompareAt P k σ i w b a :=
  ⟨cp.right,cp.left,cp.ready,cp.target,cp.source⟩

theorem pass (h : Pass w p v f) (l : ht w.word a < p.cost w.word)
    (m : ht w.word b < p.cost w.word) : CompareAt P k (lift f σ) i v (f a) (f b) :=
  ⟨cp.left.pass h l,cp.right.pass h m,h.names cp.ready,
    cp.source.imp (fun e => e.pass h l)
      (fun e => (h.image cp.left.reach.lt).map.allRows e (Nat.lt_succ_self _)),
    cp.target.imp (fun e => e.pass h m)
      (fun e => (h.image cp.right.reach.lt).map.allRows e (Nat.lt_succ_self _))⟩

theorem cross (h : Landing w r v v.stop) (l : ht w.word a < r)
    (m : ht w.word b < r) : CompareAt P k σ i v a b :=
  ⟨cp.left.cross h l,cp.right.cross h m,cp.ready.later h.later,
    cp.source.imp (fun e => e.cross h l) (keep_full h.same cp.left.reach.lt),
    cp.target.imp (fun e => e.cross h m) (keep_full h.same cp.right.reach.lt)⟩

end CompareAt

theorem ceil_left (s : ZeroY.Expr) (a b : ℕ) (l : j < k) :
    ht s a+j < (ceiling2 a b k).cost s := by rw [ceil_cost];omega

theorem ceil_right (s : ZeroY.Expr) (a b : ℕ) (l : j < k) :
    ht s b+j < (ceiling2 a b k).cost s := by rw [ceil_cost];omega

theorem swap_reserve (c : Reserve w (ceiling2 a b k) n x) :
    Reserve w (ceiling2 b a k) n x := by
  have d : ∀ z, (ceiling2 a b k).At w.word z ↔ (ceiling2 b a k).At w.word z :=
    fun _ => and_comm
  have e : (ceiling2 a b k).cost w.word = (ceiling2 b a k).cost w.word := by
    rw [ceil_cost,ceil_cost,max_comm]
  have c₀ : ∀ n x, Run.Line w.word (ceiling2 a b k) n x →
      Run.Line w.word (ceiling2 b a k) n x := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih =>
      rintro y ⟨z,t,q,r⟩
      exact ⟨z,t,⟨(d _).mp q.1,by rw [← e];exact q.2⟩,ih _ r⟩
  rcases c with c|⟨z,t,q⟩
  · exact .inl (c₀ _ _ c)
  exact .inr ⟨z,t,(d _).mp q.1,by rw [Price.cost,← e]; exact q.2⟩

#print axioms sendLeaf
#print axioms storeLeaf

end

end Value

end Run

end OneY.WeakTR
