import TBMS.PTO.TowerClosure
import TBMS.ReflectionRanks

/-! Simulation of descending sequences in the fair order. The stock of
assistants is chosen *after* a smaller point is requested. An event
uses one assistant and a change of mark uses the reserved last one. -/
namespace TBMS.PTO.Fair
open Native Relation Ordinal
noncomputable section

structure Simulation (L : Nat → Nat → Prop) (r : Expr) where
  Ready : Stage L → Nat → Expr → Prop
  Prepared : Stage L → Nat → Nat → Expr → Prop
  first : ∃ W, TransGen FiniteStep W r ∧ Ready (start L) 1 W
  supply : ∀ {s x W}, Ready s x W → ∀ N, ∃ V, TransGen FiniteStep V W ∧ Prepared s x N V
  advance : ∀ {s : Stage L} {x N W} (d : s.Move), Prepared s x (N+1) W →
    ∃ V, TransGen FiniteStep V W ∧ Prepared d.result (old d.c d.u x) N V
  renew : ∀ {s x y W}, Prepared s x 0 W → y < x →
    ∃ V, TransGen FiniteStep V W ∧ Ready s y V

namespace Simulation
variable {L : Nat → Nat → Prop} {r W : Expr} (S : Simulation L r) {m n x y : Nat}

theorem prepare (p : S.Ready (atTime L m) ((atTime L m).pos x) W)
    (hx : x < (atTime L m).n) (l : m ≤ n) (N : Nat) :
    ∃ V, TransGen FiniteStep V W ∧ S.Prepared (atTime L n) ((atTime L n).pos x) N V := by
  induction l generalizing N with
  | refl => exact S.supply p N
  | @step t l ih =>
    obtain ⟨U,h,f⟩ := ih (N+1)
    obtain ⟨V,h',g⟩ := S.advance (event L t) f
    refine ⟨V,h'.trans h,?_⟩
    rw [next,(event L t).position (hx.trans_le ((width (L:=L)).monotone l))]
    exact g

theorem descend (p : S.Ready (atTime L m) ((atTime L m).pos x) W)
    (hx : x < (atTime L m).n) (l : Lt L y x) :
    ∃ V n, TransGen FiniteStep V W ∧ y < (atTime L n).n ∧
      S.Ready (atTime L n) ((atTime L n).pos y) V := by
  let n := max m y
  have yn : y < (atTime L n).n := by_time (le_max_right _ _)
  have xn : x < (atTime L n).n := hx.trans_le (width.monotone (le_max_left _ _))
  obtain ⟨U,h,f⟩ := S.prepare p hx (le_max_left m y) 0
  obtain ⟨V,h',g⟩ := S.renew f ((at_iff yn xn).mp l)
  exact ⟨V,n,h'.trans h,yn,g⟩

variable [IsWellOrder Nat (Lt L)]

theorem rank_bound (p : S.Ready (atTime L m) ((atTime L m).pos x) W)
    (hx : x < (atTime L m).n) (a : Acc FiniteStep W) : typein (Lt L) x ≤ a.rank := by
  induction x using (IsWellFounded.wf (r:=Lt L)).induction generalizing W m with
  | h x ih =>
    apply le_of_forall_lt
    intro b l
    obtain ⟨y,rfl⟩ := typein_surj (Lt L) (l.trans (typein_lt_type _ _))
    have yx := (typein_lt_typein _).mp l
    obtain ⟨V,n,h,hy,g⟩ := S.descend p hx yx
    exact (ih y yx g hy (a.inv_of_transGen h)).trans_lt (rank_lt_of_path a h)

include S in
theorem lower (acc : Acc FiniteStep r) : type (Lt L) ≤ acc.rank := by
  obtain ⟨W,h,p⟩ := S.first
  rw [type_eq]
  exact Order.succ_le_iff.mpr ((S.rank_bound (m:=0) (x:=1) p (run L 0).pulse.2.1
    (acc.inv_of_transGen h)).trans_lt (rank_lt_of_path acc h))

end Simulation
end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.Simulation.lower
