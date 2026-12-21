import OneYTruth.WeakTR.Readout
import OneYTruth.WeakTR.SupplyLine

/-! Evidence available at a saved head and contracts tested only at real future terminals. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Ordinal
open Calibration
open scoped Classical

structure World where
  word : ZeroY.Expr
  known : Set ℕ

abbrev World.stop (w : World) := last w.word
noncomputable abbrev World.rank (w : World) := History.rank w.word
abbrev World.atCol (w : World) (p : Price) (x y : ℕ) := p.Owes w.word x y

variable {w v d : World} {P : Presentation}

/-- The order parameter is a genuine numerical expansion rank. -/
def Win (P : Presentation) (w : World) : Prop :=
  letI := P.wo
  ∀ i, (∀ j ∈ w.known, i = j ∨ P.lt i j) → typein P.lt i ≤ w.rank

theorem Win.back (e : Win P v) (h : StrictDescent v.word w.word)
    (m : v.known = w.known) : Win P w := by
  intro i l
  exact (e i (m.symm ▸ l)).trans (History.descent_lt h).le

theorem ask (e : x ∈ w.known) (step : ∀ y, P.lt y x →
    ∃ u : World, StrictDescent u.word w.word ∧ u.known = insert y w.known ∧ Win P u) :
    Win P w := by
  letI := P.wo
  intro i h
  apply le_of_forall_lt
  intro o t
  obtain ⟨j,rfl⟩ := typein_surj P.lt (t.trans (typein_lt_type P.lt i))
  have ji := (typein_lt_typein P.lt).mp t
  have a (m) (u : m ∈ w.known) : P.lt j m := by
    rcases h m u with rfl|r
    · exact ji
    exact _root_.trans ji r
  obtain ⟨u,b,k,r⟩ := step j (a x e)
  refine (r j ?_).trans_lt (History.descent_lt b)
  intro n l
  rw [k] at l
  exact (Set.mem_insert_iff.mp l).elim (fun r => .inl r.symm) (fun g => .inr (a n g))

theorem sufficient (P : Presentation) (n N : ℕ) (h : ∀ (t : GeneratedExpr) L q,
    List.length L = n → Seed.Ready t.val L q N → ∀ i, Win P ⟨t.val,{i}⟩) :
    P.otp < rho point := by
  obtain ⟨t,L,q,r,l,k⟩ := stages n N
  letI := P.wo
  have b : P.otp ≤ Order.succ (rho t) := by
    apply le_of_forall_lt
    intro o z
    obtain ⟨i,rfl⟩ := typein_surj P.lt z
    have a : typein P.lt i ≤ History.rank t.val := h _ _ _ l k i i
      (fun _ a => .inl (Set.mem_singleton_iff.mp a).symm)
    rw [History.exact_rank] at a
    exact a.trans_lt (Order.lt_succ _)
  exact (b.trans (Order.succ_le_iff.mpr (r.trans_lt (terms_strict (Nat.lt_succ_self _))))).trans_lt
    (term_lt _)

structure Image (w : World) (x : ℕ) (v : World) (f : ℕ → ℕ) : Prop where
  rank : v.rank ≤ w.rank
  news : w.known ⊆ v.known
  map : Carry w.word v.word (x+1) f

structure Future (w : World) (x : ℕ) (v : World) (f : ℕ → ℕ) : Prop extends Image w x v f where
  step : v.rank < w.rank
  endAt : f x = v.stop

theorem Image.short (m : Image w y v f) (l : x ≤ y) : Image w x v f :=
  ⟨m.rank,m.news,m.map.shorten (Nat.succ_le_succ l)⟩

theorem Image.comp (m : Image w x v f) (l : Image v (f x) d g) :
    Image w x d (g ∘ f) :=
  ⟨l.rank.trans m.rank,m.news.trans l.news,
    m.map.thenMap l.map (fun _ i => Nat.lt_succ_of_le (m.map.mono.monotone (Nat.le_of_lt_succ i)))⟩

theorem Image.later (m : Image w x v f) (l : Future v (f x) d g) :
    Future w x d (g ∘ f) :=
  ⟨m.comp l.toImage,l.step.trans_le m.rank,l.endAt⟩

theorem Future.link (m : Future w y v f) {p : Price} (h : p.Owes w.word x y) :
    (p.map f).Owes v.word (f x) v.stop :=
  m.endAt ▸ h.rename m.map (Nat.lt_succ_self _)

theorem Future.line (m : Future w y v f) {p : Price} (h : Line w.word p n y) :
    Line v.word (p.map f) n v.stop :=
  m.endAt ▸ h.move m.map (Nat.lt_succ_self _)

theorem call {p : Price} (e : p.Owes w.word x w.stop) (h : top w.word x = 1)
    (l : 0 < p.cost w.word) :
    ∃ u : World, Future w x u (redirect x u.stop) ∧ u.known = w.known ∧
      Door w.word u.word x (p.cost w.word) := by
  obtain ⟨s,d⟩ := enter e.2 l h
  have b := History.descent_lt d.step
  exact ⟨⟨s,w.known⟩,⟨⟨b.le,Set.Subset.rfl,d.restore⟩,b,redirect_self _ _⟩,rfl,d⟩

#print axioms sufficient
#print axioms call

end Run

end OneY.WeakTR
