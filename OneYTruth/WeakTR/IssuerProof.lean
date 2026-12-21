import OneYTruth.WeakTR.RequestChild

/-! Realize the private progress test, allocating both program heads before issuance. -/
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

namespace Issuer
variable (h : Issuer w E a x y)
include h

theorem prog (r : Reserve w (.lit 13) (n+2) w.stop)
    (k : ℕ) (rest : ∀ v, Landing w 13 v v.stop → Reserve v (.lit 13) (n+1) v.stop →
      (progressive P E (token P k E a)).Has v → Win P v) : Win P w := by
  let F := increments P E (token P k E a)
  have s := h.ready.later h.before.le
  have t := token_ok P k h.ready h.before
  have d : F.Bound w.stop := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro f g m
    simp only [F,increments,s.fixed m,
      show (token P k E a).map f = (token P k E a).map g from RealName.sort.support t m]
  apply bind_all (F:=F) r d (by exact ⟨⟨trivial,trivial⟩,trivial⟩) (by change 9 < 13; decide) _ rest
  intro v f p z i _ l
  have t₀ := h.pass p (by change 0 < 13; decide)
  dsimp only [F,increments] at l
  rw [token_map] at l
  have u := token_ok P k t₀.ready t₀.before
  have q := prior_bound (t₀.ready.later t₀.before.le) u P i
  have b := (u i).1
  apply makeFun z ⟨q.arr b P,by exact ⟨⟨trivial,trivial⟩,trivial⟩,by change 7 < 13; decide⟩ q b
  · intro t g j v₀ m k₀
    rw [prior_map,token_map] at m
    change (recv P (((token P k (E.map f) (f a)).map g).get i)).Has t at k₀
    rw [token_map] at k₀
    have w₀ : Reserve t (.lit 8) n t.stop := by
      rcases v₀ with ⟨b,e,c,_⟩|⟨b,e,c⟩
      · exact .inr ⟨b,e,trivial,down c.2 (show 9 ≤ 13 by decide)⟩
      exact .inr ⟨b,e,trivial,down c.2 (show 9 ≤ 14 by decide)⟩
    exact (t₀.pass j (by change 0 < 13; decide)).release w₀ m k₀
  intro t j _ d₀
  exact Has.send (l.cross j (by change 8 < 13; decide)) d₀

theorem allItems (r : Reserve w (.lit 13) (n+3) w.stop)
    (l : (arr P (progressive P E (token P k E a)) (itemAll P (token P k E a))).Has w)
    (m : Return P k E j w a b) (g : full w.word a b) (z : b < w.stop) : Win P w := by
  apply h.prog r k
  intro v t y d
  have t₀ := h.cross t (by decide)
  have p := token_ok P k t₀.ready t₀.before
  have f : (itemAll P (token P k E a)).Bound v.stop := by
    intro f g s
    rw [item_map,item_map,show (token P k E a).map f = (token P k E a).map g from
      RealName.sort.support p s]
  have l₁ : (arr P (progressive P E (token P k E a)) (itemAll P (token P k E a))).Has v :=
    l.cross t (by change 10 < 13; decide)
  have r₀ := t.image z
  apply takeArg y ⟨f.recv P,trivial,by change 5 < 13; decide⟩ _ f
  · intro u q _ p₀
    exact Has.apply (l₁.cross q (by change 10 < 13; decide))
      (d.cross q (by change 9 < 13; decide)) p₀
  intro u f j₀ s d₀
  have q := j₀.image (t.below z)
  rw [item_map,token_map] at d₀
  have r₁ := r₀.comp q
  have a₀ := r₁.map.allRows g (Nat.lt_succ_self _)
  apply (m.move r₁).stub (h.ready.shift r₁.map.mono) a₀ (j₀.before (t.below z)) s (by decide)
  intro o e _ v₀
  have d₁ : (itemAll P (token P k (E.map f) (f a))).Has o :=
    d₀.cross e (by change 4 < 13; decide)
  apply Has.inst (F:=items (token P k (E.map f) (f a))) d₁ (x:=j) trivial
  simpa only [items,RealName.ident] using! v₀

end Issuer
#print axioms Issuer.prog
#print axioms Issuer.allItems

end

end Value

end Run

end OneY.WeakTR
