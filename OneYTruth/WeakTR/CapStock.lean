import OneYTruth.WeakTR.CapOrder

/-! The first chip of a two-chip payment contributes to every strict cone point. For a single-chip payment the paying chip itself contributes. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def Front (s : ZeroY.Expr) (a x : ℕ) :=
  Cap s x a ∧ par s 0 x = some a

def Exposed (s : ZeroY.Expr) (a y x : ℕ) :=
  Front s a x ∧ (y < x ∨ anc s 0 x y)

theorem Exposed.earlier (e : Exposed s a y x) (l : z ≤ y) (t : top s z = 1) :
    Exposed s a z x := by
  refine ⟨e.1,?_⟩
  rcases lt_trichotomy z x with u|rfl|u
  · exact .inl u
  · exact ((by decide : (2:ℕ) ≠ 1) (e.1.1.profile.2.1.symm.trans t)).elim
  obtain h := e.2.resolve_left (by omega)
  rcases l.eq_or_lt with rfl|l
  · exact .inr h
  exact .inr (between h u l)

theorem Cap.last_exposed (e : Cap s (last s) a) (t : top s y = 1) (v : y < last s) :
    (Exposed s a y (last s)) ∨
    ∃ f, Exposed s a y f ∧ par s 0 (last s) = some f ∧ 0 < ht s a := by
  rcases e.bottom with h|⟨f,h,l,g,p⟩
  · exact .inl ⟨⟨e,h⟩,.inl v⟩
  right
  refine ⟨f,⟨⟨l,g⟩,?_⟩,h,p⟩
  rcases lt_trichotomy y f with u|rfl|u
  · exact .inl u
  · exact ((by decide : (2:ℕ) ≠ 1) (l.profile.2.1.symm.trans t)).elim
  exact .inr (between (.direct h) u v)

theorem Cap.rivals (e : Cap s (last s) a) (d : Front s a x) (f : Front s a y)
    (h : anc s 0 x (last s)) (k : anc s 0 y (last s)) : x = y :=
  Option.some.inj ((d.1.companion e h).2.symm.trans (f.1.companion e k).2)

theorem Front.exposed_chain (v : y < last s) (t : top s y = 1)
    (d : Front s a x) (h : anc s 0 x (last s)) : Exposed s a y x := by
  refine ⟨d,?_⟩
  rcases lt_trichotomy y x with u|rfl|u
  · exact .inl u
  · exact ((by decide : (2:ℕ) ≠ 1) (d.1.profile.2.1.symm.trans t)).elim
  exact .inr (between h u v)

#print axioms Cap.last_exposed
#print axioms Cap.rivals

end Seed

end OneY.WeakTR
