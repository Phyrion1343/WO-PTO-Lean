import OneYTruth.WeakTR.Receipt

/-! Programs have finite support in their source word. The price is a bound only on the exposed interface. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

/-- Equality of transports on the stored prefix. -/
def Prior (a : ℕ) (f g : ℕ → ℕ) := ∀ i, i < a → f i = g i

def Reads (a : ℕ) (K : Test) :=
  ∀ f g, Prior a f g → K f = K g

variable {K J : Test}

theorem Prior.comp (d : Prior a f g) (h : ℕ → ℕ) : Prior a (h ∘ f) (h ∘ g) :=
  fun i l => congrArg h (d i l)

theorem Prior.short (d : Prior a f g) (l : b ≤ a) : Prior b f g :=
  fun i m => d i (m.trans_le l)

theorem Reads.later (d : Reads a K) (l : a ≤ b) : Reads b K :=
  fun _ _ e => d _ _ (e.short l)

theorem Reads.move (d : Reads a K) (h : StrictMono f) : Reads (f a) (K.rebase f) :=
  fun _ _ e => d _ _ (fun _ j => e _ (h j))

/-- All changes above the saved prefix are allowed. This formulation
tests the program body only in strictly smaller words. -/
def Stored (w : World) (x : ℕ) (K : Test) :=
  ∀ v g, Future w x v g → ∀ h, Prior x g h → K h v

theorem Stored.move (d : Stored w x K) (m : Image w x v f) :
    Stored v (f x) (K.rebase f) := by
  intro u g e h l
  exact d u _ (m.later e) (h ∘ f) (fun i a => l _ (m.map.mono a))

theorem Stored.of_reads (a : Reads x K) (z : Filed w x K) : Stored w x K := by
  intro v g m h l
  rw [← a _ _ l]; exact z _ _ m

structure Program (w : World) (b : ℕ) (p : Price) (K : Test) : Prop where
  saved : ∃ x, top w.word x = 1 ∧ p.Owes w.word x b ∧ Stored w x K

namespace Program

theorem move (d : Program w b p K) (e : Image w b v f) :
    Program v (f b) (p.map f) (K.rebase f) := by
  obtain ⟨x,t,c,h⟩ := d.saved
  exact ⟨f x,(e.map.tip (Nat.lt_succ_of_le c.lt.le)).trans t,
    c.rename e.map (Nat.lt_succ_self _),h.move (e.short c.lt.le)⟩

theorem across (d : Program w w.stop p K) (e : Landing w k v b) (l : p.cost w.word < k) :
    Program v b p K := by
  obtain ⟨x,t,c,h⟩ := d.saved
  exact ⟨x,(e.same.topValue c.lt).symm.trans t,e.owe c l,h.move (e.image c.lt)⟩

theorem run (h : Program w w.stop p K) (l : 0 < p.cost w.word) :
    ∃ v : World, StrictDescent v.word w.word ∧ v.known = w.known ∧
      Landing w (p.cost w.word) v v.stop ∧ K id v := by
  obtain ⟨x,t,c,d⟩ := h.saved
  obtain ⟨u,h,n,m⟩ := call c t l
  have e := d _ _ h id (fun _ i => redirect_before i)
  exact ⟨u,m.step,n,Landing.door t m (le_of_eq n.symm),e⟩

theorem alloc (c : Reserve w p (n+1) w.stop) (a : Reads w.stop K)
    (b : q.At w.word w.stop) (l : q.cost w.word < p.cost w.word)
    (body : ∀ v x, Landing w (p.cost w.word) v x → ∀ u f, Future v x u f →
      Reserve u (p.map f) n u.stop → K f u)
    (rest : ∀ v, Landing w (p.cost w.word) v v.stop → Reserve v p n v.stop →
      Program v v.stop q K → Win P v) :
    Win P w := by
  obtain ⟨v,x,m,t⟩ := c.space Set.Subset.rfl
  apply Win.back _ m.step t
  apply rest v m.second m.right
  refine ⟨x,m.one,⟨m.first.price b l,?_⟩,Stored.of_reads (a.later m.first.later) ?_⟩
  · rw [← b.agree m.first.same le_rfl]
    exact m.path _ l
  intro u f h
  exact body _ _ m.first _ _ h (m.left.run h)

end Program

#print axioms Program.run
#print axioms Program.alloc

end Run

end OneY.WeakTR
