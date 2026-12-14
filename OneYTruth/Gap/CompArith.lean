import OneYTruth.Gap.CompNumeric

/-! Atomic arithmetic truth and its logical closure on the finite
budgets. Truth is used only in the number language. -/
namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}

def Eval (N : Numeric D P) (p : F K r m) (Q : (ℕ → ℕ) → Prop) :=
  ∃ n, ∀ w v, N.finite n w → D.ok w v → ¬ D.win w →
    ∀ d, D.has w d v p → Claim.Signed d (Q v.num)

variable {Q T : (ℕ → ℕ) → Prop}

variable {N} in
theorem Eval.congr (e : N.Eval p Q) (h : ∀ x, Q x ↔ T x) : N.Eval p T := by
  rwa [← show Q = T from funext fun x => propext (h x)]

include N in
theorem atom {a : Atom K r m} (t : ∀ v : Vals R O, NumAtom v a (Q v.num)) :
    N.Eval (.atom a) Q := by
  refine ⟨1,?_⟩
  intro w v c ok l d x
  cases d
  · exact Claim.neg.mpr fun h => l (N.yes (t v) h ok c x)
  exact Claim.pos.mpr (Classical.byContradiction fun h => l (N.no (t v) h ok x))

variable {N}

theorem Eval.imp (a : N.Eval p Q) (b : N.Eval q T) :
    N.Eval (p.imp q) (fun σ => Q σ → T σ) := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  refine ⟨max n m + 2,?_⟩
  intro w x c ok l d y
  cases d
  · refine Claim.neg.mpr fun g => l ?_
    apply N.allocate true (p.imp q) trivial c ok
    · intro t f a k z
      by_contra r
      have h := a.ok ok
      exact (Claim.neg.mp (v _ _ (N.small (by omega) k) h r false z.2))
        (g (Claim.pos.mp (u _ _ (N.small (by omega) k) h r true z.1)))
    exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) z
  refine Claim.pos.mpr fun i => Classical.byContradiction fun j => l ?_
  apply N.allocate false p trivial c ok
  · intro t f a k z
    have h := a.ok ok
    apply N.allocate false q trivial k h
    · intro t' f' a' k' z'
      by_contra r
      exact j (Claim.pos.mp (v _ _ (N.small (le_max_right _ _) k') (a'.ok h) r true z'))
    exact fun _ _ a' _ z' =>
      N.invoke (a'.ok h) (a'.has h (a.has ok y)) ⟨a'.has h z,z'⟩
  intro t f a k z
  by_contra r
  exact (Claim.neg.mp (u _ _ (N.small (by omega) k) (a.ok ok) r false z)) i

theorem Eval.all (x : ℕ) (a : N.Eval p Q) :
    N.Eval (.all .num x p) (fun σ => ∀ i, Q (update σ x i)) := by
  obtain ⟨n,u⟩ := a
  refine ⟨n+1,?_⟩
  intro w v c ok l d y
  cases d
  · refine Claim.neg.mpr fun g => l ?_
    apply N.allocate true (.all .num x p) trivial c ok
    · rintro t f a k ⟨i,h,z⟩
      by_contra r
      exact (Claim.neg.mp (u _ _ k (N.write (a.ok ok) h x) r false z)) (g i)
    exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) z
  refine Claim.pos.mpr fun i => Classical.byContradiction fun j => l ?_
  have h := N.write ok (N.num _ i) x
  apply N.allocate false p trivial c h
  · intro t f a k z
    by_contra r
    exact j (Claim.pos.mp (u _ _ k (a.ok h) r true z))
  exact fun _ _ a _ z => N.invoke (a.ok ok) (a.has ok y) ⟨i,N.num _ i,z⟩

theorem Eval.neg (a : N.Eval p Q) : N.Eval p.neg (fun σ => ¬Q σ) :=
  a.imp (atom (Q:=fun _ => False) N fun _ => .bot)

theorem Eval.both (a : N.Eval p Q) (b : N.Eval q T) :
    N.Eval (p.both q) (fun σ => Q σ ∧ T σ) :=
  (a.imp b.neg).neg.congr fun _ => by tauto

theorem Eval.ex (x : ℕ) (a : N.Eval p Q) :
    N.Eval (F.ex .num x p) (fun σ => ∃ i, Q (update σ x i)) :=
  (a.neg.all x).neg.congr fun _ => by simp

variable (N)
include N

theorem first (p : Formula) (t : p.firstOrder) :
    N.Eval (F.numbers p) (fun σ => p.forget.Real standard (fun _ => False) σ) := by
  induction p with
  | eq x y => exact atom N (fun v => .eq x y)
  | rel i x y => exact atom N (fun v => .test i x y)
  | neg _ ih => exact (ih t).neg
  | and _ _ ih jh => exact (ih t.1).both (jh t.2)
  | ex x _ ih => exact (ih t).ex x
  | mem | exSet => exact t.elim

theorem arithmetic {p : Formula} (t : numberTruth p) : D.supplies (F.numbers p) := by
  obtain ⟨n,u⟩ := N.first p t.1
  refine ⟨0,?_⟩
  intro w v c ok r
  by_contra f
  exact Claim.neg.mp (u w v (N.start c n) ok f false r) (t.2 _)

#print axioms arithmetic
#print axioms Eval.imp
#print axioms Eval.all
end Numeric
end OmegaY.PTO.Gap.Comp
