import OneYTruth.WeakTR.Wake

/-! Opening one frozen public panel, without granting its permissions to a private program. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

/-- The hidden issuer is the public T with two *new* leaves. The
import leg for the proof of well-ordering bypasses both of them. -/
structure Opened (s u : ZeroY.Expr) (e : Entry) (b x y a : ℕ) : Prop where
  step : StrictDescent u s
  keep : Fixes s u (last s)
  work : Duo u e.T x y
  fresh : b < x
  origin : last s = x
  pays : full u a (last u)
  high : 13 < ht u a
  one : top u a = 1
  incoming : ∀ {i j}, anc s i j e.A → i ≤ 13 → anc u i j a
  floor : anc u 0 y a

theorem unlock (d : Usable s e b) (w : b < last s) (t : anc s 0 b (last s)) :
    ∃ u x y a, Opened s u e b x y a := by
  have r := d.access.trans t
  have h := d.later.trans w
  have g : e.f ≤ e.d := by unfold Entry.d; omega
  obtain ⟨u,f,m⟩ := split_at r (.inr rfl) g h
  have t₀ := m.fixed _ d.gap
  have a₀ := m.fixed _ (d.main.lt.trans d.gap)
  have l := Nat.lt_succ_self e.d
  have a := d.work.lt.trans l
  have D := m.new.pair d.duo (d.sleep.internal.lt.trans l)
  rw [t₀] at D
  have leg : par u 0 (f e.D) = some (f e.g) := by
    rw [m.leg _ _ d.work.lt.le (.inr rfl),d.third]; rfl
  have q : full u e.A (f e.D) := by
    have j := m.new.allRows d.side a
    rw [a₀] at j
    exact j
  have high := d.high.trans_eq (m.old.height (d.side.lt.trans (d.work.lt.trans h)))
  refine ⟨u,f e.f,f e.g,f e.D,m.descent,m.old,D,w.trans_eq m.root.symm,m.root.symm,?_,
    d.sideHigh.trans_le (m.new.taller a),(m.new.tip a).trans d.topD,?_,.direct leg⟩
  · rw [m.terminal]
    exact m.new.allRows d.work l
  intro i j v k
  exact ((keep_anc m.old (d.side.lt.trans (d.work.lt.trans h))).mp v).trans
    (down q (k.trans high.le))

/-- The user needs a true spare column after the return address. -/
structure Mail (s u : ZeroY.Expr) (e : Entry) (b : ℕ) (f : ℕ → ℕ) : Prop where
  step : StrictDescent u s
  keep : Fixes s u (last s)
  archive : Carry s u (b+1) f
  fixed : ∀ i, i < e.z → f i = i
  first : f e.z = last s
  spare : f b < last u
  reaches : anc u 0 (f b) (last u)
  incoming : ∀ {i j}, anc s i j (last s) → i < 13 → anc u i j (f e.A)

theorem mail (d : Usable s e b) (l : anc s 13 b (last s))
    (r : anc s 0 b c) (w : c < last s) : ∃ u f, Mail s u e b f := by
  have t := d.main.lt.trans d.reach.lt
  obtain ⟨u,f,m⟩ := split_at (d.charge.trans l) (.inl d.topZ)
    (d.charge.lt.trans r.lt).le w
  have j := m.new.link r (Nat.lt_succ_self _)
  rw [← m.terminal] at j
  refine ⟨u,f,m.descent,m.old,m.new.shorten (Nat.succ_le_succ r.lt.le),m.fixed,
    m.root,j.lt,j,?_⟩
  intro i x h p
  exact (m.cross _ _ h p).trans (down (m.new.link d.link
    ((t.trans r.lt).trans (Nat.lt_succ_self _))) p.le)

#print axioms unlock
#print axioms mail

end Seed

end OneY.WeakTR
