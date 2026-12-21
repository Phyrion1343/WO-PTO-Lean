import OneYTruth.WeakTR.Barrier

/-! Common transport obligations for full blocks, including memories with a dormant user. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}

def Entry.map (f : ℕ → ℕ) (e : Entry) : Entry := ⟨f e.z,f e.A,f e.T,f e.f⟩

theorem Entry.map_id (e : Entry) : e.map id = e := rfl
theorem Entry.map_map (e : Entry) : (e.map f).map g = e.map (g ∘ f) := rfl

/-- A public panel is indexed by its user. Avoid assuming that a
standalone panel transports across a cut made through its own interior. -/
structure Carry (s u : ZeroY.Expr) (n : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  taller : ∀ {x}, x < n → ht s x ≤ ht u (f x)
  tip : ∀ {x}, x < n → top u (f x) = top s x
  bottom : ∀ {x y}, y < n → (anc u 0 (f x) (f y) ↔ anc s 0 x y)
  link : ∀ {i x y}, anc s i x y → y < n → anc u i (f x) (f y)
  allRows : ∀ {x y}, full s x y → y < n → full u (f x) (f y)
  room : ∀ {x y i}, full s x y → ht s x+i ≤ ht s y → y < n → ht u (f x)+i ≤ ht u (f y)
  toll : ∀ {x y z i}, full s z x → anc s (ht s z+i) x y → y < n →
    anc u (ht u (f z)+i) (f x) (f y)
  leaf : ∀ {x y z}, Chip s x (ht s y+1) 2 z y → 0 < ht s y → x < n →
    Chip u (f x) (ht u (f y)+1) 2 (f z) (f y)
  plate : ∀ {e y}, Usable s e y → y < n →
    (e.map f).g = f e.g ∧ (e.map f).D = f e.D ∧ (e.map f).d = f e.d ∧
    par u 0 (f e.D) = some (f e.g)

namespace Carry
variable (h : Carry s u n f)
include h

theorem entry (w : Usable s e y) (l : y < n) :
    Usable u (e.map f) (f y) := by
  obtain ⟨eqg,eqD,eqd,g⟩ := h.plate w l
  have T := w.reach.lt.trans l
  have A := w.main.lt.trans T
  have d := w.later.trans l
  have D := w.work.lt.trans d
  have fr := w.access.lt.trans l
  have gr := w.sleep.internal.lt.trans d
  have pt := Nat.zero_lt_of_lt (w.high.trans (full_lt w.main))
  have pd := Nat.zero_lt_of_lt w.sideHigh
  have same : (e.map f).T = f e.T := rfl
  refine ⟨⟨h.link w.link A,(h.tip (w.link.lt.trans A)).trans w.topZ,
    w.high.trans_le (h.taller A),h.allRows w.main T,
    (h.tip T).trans w.topT,h.mono w.gap,h.leaf w.first pt fr,?_,?_,?_,?_,?_,?_⟩,
    h.allRows w.reach l,h.link w.access l,?_,?_⟩
  · rw [eqg,same]; exact h.leaf w.second pt gr
  · rw [eqD]; exact h.allRows w.side D
  · rw [eqD]; exact w.sideHigh.trans_le (h.taller D)
  · rw [eqD]; exact (h.tip D).trans w.topD
  · rw [eqD,eqg]; exact g
  · rw [eqd,eqD]; exact h.leaf w.fourth pd d
  · rw [eqg]; exact mt (h.bottom l).mp w.skipped
  rw [eqd]; exact h.mono w.later

theorem shorten (l : m ≤ n) : Carry s u m f :=
  ⟨h.mono,fun x => h.taller (x.trans_le l),fun x => h.tip (x.trans_le l),
    fun y => h.bottom (y.trans_le l),fun a y => h.link a (y.trans_le l),
    fun a y => h.allRows a (y.trans_le l),fun a b y => h.room a b (y.trans_le l),
    fun a b y => h.toll a b (y.trans_le l),fun a b y => h.leaf a b (y.trans_le l),
    fun a y => h.plate a (y.trans_le l)⟩

end Carry

#print axioms Carry.entry

end Seed

end OneY.WeakTR
