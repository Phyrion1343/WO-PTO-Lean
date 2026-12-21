import OneYTruth.WeakTR.ColumnLink

/-! For each externally fixed finite length the initial row has all prices up to the preceding point. The construction never chooses a sequence of classes in the number model. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

theorem more (o : IsOrd d) (v : mem a d) :
    ∃ K x, M.Column d K ∧ IsOrd x ∧ mem a x ∧ (∀ i, mem i d → K i x) := by
  obtain ⟨K,C⟩ := M.column s o
  obtain ⟨b,t,h⟩ := ordinal_next o
  obtain ⟨x,k,l,r⟩ := C.high s t h.1
  exact ⟨K,x,C,k,k.1 _ l _ (t.1 _ h.1 _ v),r⟩

variable {M}
theorem Column.later {T : Obj A} (c : M.Column d K) (h : M.Column T J) (l : mem d T)
    (m : mem i d) (p : K i x) : J i x :=
  (agreement s (F:=M.outer) (J:=K) (K:=J) c.wide h.wide c.ord c.recurs h.recurs
    (fun _ z => h.ord.1 _ l _ z) _ m _).mp p

structure Ray (M : Language A) (n : ℕ) (f : ℕ → Obj A) (d : Obj A) (K : Class₂ A) : Prop where
  column : M.Column d K
  last : mem d (f n)
  ord : ∀ i, i ≤ n → IsOrd (f i)
  inc : ∀ i j, i < j → j ≤ n → mem (f i) (f j)
  cover : ∀ i, i < n → mem (f i) d
  supports : ∀ i j, i < j → j ≤ n → ∀ q, mem q (f i) ∨ q = f i → K q (f j)

theorem ray (M : Language A) (b : Obj A) (o : IsOrd b) (n : ℕ) :
    ∃ f d K, M.Ray n f d K ∧ mem b (f 0) := by
  induction n with
  | zero =>
    obtain ⟨K,c⟩ := M.column s o
    obtain ⟨x,h,r⟩ := ordinal_next o
    refine ⟨fun _ => x,b,K,⟨c,r.1,fun _ _ => h,?_,?_,?_⟩,r.1⟩ <;>
      intros <;> omega
  | succ n ih =>
    obtain ⟨f,d,K,H,m⟩ := ih
    obtain ⟨a,t,l⟩ := ordinal_next (H.ord n le_rfl)
    obtain ⟨u,v,p,r⟩ := (M.column s t).choose_spec.high s
      (a:= (ordinal_next t).choose) (ordinal_next t).choose_spec.1
        (ordinal_next t).choose_spec.2.1
    let J := (M.column s t).choose
    have c : M.Column a J := (M.column s t).choose_spec
    have w : mem a u := v.1 _ p _ (ordinal_next t).choose_spec.2.1
    have last : mem d a := t.1 _ l.1 _ H.last
    have inside (i : ℕ) (b : i ≤ n) : mem (f i) a := by
      rcases b.eq_or_lt with rfl|lt
      · exact l.1
      exact t.1 _ l.1 _ (H.inc i n lt le_rfl)
    let g i := if i ≤ n then f i else u
    have early (i) (e : i ≤ n) : g i = f i := if_pos e
    have late : g (n+1) = u := if_neg (by omega)
    refine ⟨g,a,J,⟨c,late.symm ▸ w,?_,?_,?_,?_⟩,by rw [early 0 (by omega)]; exact m⟩
    · intro i k
      rcases k.eq_or_lt with rfl|h
      · rwa [late]
      rw [early i (by omega)]
      exact H.ord _ (by omega)
    · intro i j h k
      rw [early i (by omega)]
      rcases k.eq_or_lt with rfl|z
      · rw [late]
        exact v.1 _ w _ (inside i (by omega))
      rw [early j (by omega)]
      exact H.inc _ _ h (by omega)
    · intro i k
      rw [early i (by omega)]
      exact inside i (by omega)
    intro i j h k q e
    rw [early i (by omega)] at e
    rcases k.eq_or_lt with rfl|z
    · rw [late]
      apply r
      rcases e with b|rfl
      · exact t.1 _ (inside i (by omega)) _ b
      exact inside i (by omega)
    rw [early j (by omega)]
    have a₀ := H.cover i (by omega)
    have iq : mem q d := e.elim (fun b => H.column.ord.1 _ a₀ _ b) (fun b => b.symm ▸ a₀)
    exact H.column.later s c last iq (H.supports i j h (by omega) _ e)

theorem Ray.full {n : ℕ} {f : ℕ → Obj A} (H : M.Ray n f d K)
    {i j k : ℕ} (p : i < j) (r : j < k) (b : k ≤ n) (l : mem x (f i) ∨ x = f i) :
    M.edge x (f j) (f k) := by
  have a := H.cover i (by omega)
  have u : mem x d := l.elim (fun v => H.column.ord.1 _ a _ v) (fun v => v.symm ▸ a)
  exact H.column.compare s u (H.supports _ _ p (by omega) _ l)
    (H.supports _ _ (p.trans r) b _ l) (H.inc _ _ r b)

#print axioms ray
#print axioms Ray.full
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
