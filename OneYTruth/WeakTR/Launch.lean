import OneYTruth.WeakTR.Unlock

/-! First entry into the private branch with an arbitrary finite stock of real heads. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure Launched (s u : ZeroY.Expr) (e : Entry) (b N x y : ℕ) (f q : ℕ → ℕ) : Prop where
  step : StrictDescent u s
  keep : Fixes s u (last s)
  archive : Carry s u (b+1) f
  fixed : ∀ i, i < e.z → f i = i
  first : f e.z = last s
  saved : Usable u (e.map f) (f b)
  fresh : f b < x
  work : Duo u (f e.T) x y
  past : y < q 0
  endAt : last u = q N
  order : StrictMono q
  high : ∀ j, j ≤ N → 13 < ht u (q j)
  head : ∀ j, j ≤ N → top u (q j) = 1
  floor : ∀ j, j ≤ N → anc u 0 y (q j)
  receive : ∀ {i l}, anc s i l (last s) → i < 13 → ∀ j, j ≤ N → anc u i l (q j)
  route : ∀ {i j r}, i < j → j ≤ N → r ≤ 13 → anc u r (q i) (q j)

theorem launch (d : Usable s e b) (l : anc s 13 b (last s))
    (r : anc s 0 b c) (w : c < last s) (p : 0 < N) :
    ∃ u x y f q, Launched s u e b N x y f q := by
  obtain ⟨t,f,m⟩ := mail d l r w
  have D := m.archive.entry d (Nat.lt_succ_self _)
  obtain ⟨v,x,y,a,h⟩ := unlock D m.spare m.reaches
  obtain ⟨u,q,j⟩ := batch h.pays p
  have pv : last t ≤ last v := h.origin.trans_le
    (h.work.order.trans (h.floor.lt.trans h.pays.lt)).le
  have k : Fixes t u (last t) := combine h.keep j.stays le_rfl pv
  have k₀ : last s ≤ last t := m.first.symm.trans_le
    ((m.archive.mono d.charge.lt).trans m.spare).le
  have A := m.archive.after k (fun _ z =>
    (m.archive.mono.monotone (Nat.le_of_lt_succ z)).trans_lt m.spare)
  have g := h.floor.lt.trans h.pays.lt
  refine ⟨u,x,y,f,q,j.step.trans (h.step.trans m.step),combine m.keep k le_rfl k₀,
    A,m.fixed,m.first,A.entry d (Nat.lt_succ_self _),h.fresh,j.carry.pair h.work g,
    h.floor.lt.trans_eq j.first.symm,j.target,j.order,
    fun i v => h.high.trans_eq (j.heights i v).symm,
    fun i v => (j.heads i v).trans h.one,j.stored _ _ h.floor,?_,?_⟩
  · intro i l v₀ t₀ n o
    exact j.stored _ _ (h.incoming (m.incoming v₀ t₀) t₀.le) n o
  intro i l r r₀ t₀ v₀
  exact j.route i l r r₀ t₀ (v₀.trans_lt h.high)

#print axioms launch

end Seed

end OneY.WeakTR
