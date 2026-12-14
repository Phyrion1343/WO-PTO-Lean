import OneYTruth.Gap.AuxBase

/-! Semantic use of the ordinal rules, with a check of the fresh
threshold variable and a separate extensional version of each rule. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

theorem Atom.used_slot {s : Kind} {x : ℕ} (a : Atom K r m) (h : a.used s x) :
    x ∈ a.slots := by
  cases a <;> simp only [Atom.used,Atom.slots,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] at * <;> grind

theorem F.free_slot {s : Kind} {x : ℕ} (p : F K r m) (h : p.free s x) : x ∈ p.slots := by
  induction p with
  | atom a => exact a.used_slot h
  | imp p q left right =>
    rcases h with a|a
    · exact Finset.mem_union_left _ (left a)
    · exact Finset.mem_union_right _ (right a)
  | all _ _ _ ih => exact ih h.2

theorem F.fresh (p : F K r m) (s : Kind) (x : ℕ) :
    ∃ y, x ≠ y ∧ ¬p.free s y := by
  let n := max x (p.slots.sup id)
  refine ⟨n+1,by unfold n; omega,fun h => ?_⟩
  have a : n+1 ≤ p.slots.sup id := Finset.le_sup (f:=id) (p.free_slot h)
  unfold n at *
  omega

theorem F.skip (v : Val N R O) (B : Frame K r m N R O) {x y : ℕ}
    (ne : x ≠ y) {p : F K r m} (f : ¬p.free .ord y) (a b : O) :
    B.holds {v with ord := update (update v.ord y a) x b} p ↔
      B.holds {v with ord := update v.ord x b} p := by
  rw [update_comm ne.symm]
  exact F.fresh_ord B {v with ord := update v.ord x b} a f

namespace Good
variable {S : Signature K r m} {B : Frame K r m N R O} [LinearOrder O] (h : Good B S)
include h

theorem ordInd (v : Val N R O) (x : ℕ) (p : F K r m) (P : O → Prop)
    (e : ∀ a, B.holds {v with ord := update v.ord x a} p ↔ P a)
    (step : ∀ a, (∀ b, b < a → P b) → P a) : ∀ a, P a := by
  obtain ⟨y,ne,f⟩ := p.fresh .ord x
  have t := h.sat _ (Axiom.ordInd x y p ne f) v
  have l : ∀ a b, B.holds {v with ord := update (update v.ord y a) x b} p ↔ P b :=
    fun a b => (F.skip _ _ ne f _ _).trans (e _)
  simp only [F.induction,Frame.holds,Frame.atom,update_self,update_of_ne ne.symm,
    l,h.lt,h.o,e] at t
  exact t fun a ih b eq => eq.symm ▸ step a ih

theorem least (v : Val N R O) (x : ℕ) (p : F K r m) (P : O → Prop)
    (e : ∀ a, B.holds {v with ord := update v.ord x a} p ↔ P a)
    (ex : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  by_contra fail
  obtain ⟨a,t⟩ := ex
  refine h.ordInd v x p.neg (fun z => ¬P z) (fun b => not_congr (e b)) ?_ a t
  exact fun b ih q => fail ⟨b,q,fun c w => le_of_not_gt fun d => ih c d w⟩

theorem bound (v : Val N R O) (n x : ℕ) (p : F K r m) (P : N → O → Prop)
    (e : ∀ i a, B.holds {v with num := update v.num n i, ord := update v.ord x a} p ↔ P i a)
    (given : ∀ i, ∃ a, P i a) : ∃ b, ∀ i, ∃ a, a < b ∧ P i a := by
  obtain ⟨y,ne,f⟩ := p.fresh .ord x
  have t := h.sat _ (Axiom.bounded n x y p ne f) v
  have l : ∀ i a b, B.holds {v with num := update v.num n i, ord := update (update v.ord y a) x b} p ↔ P i b :=
    fun i a b => (F.skip {v with num := update v.num n i} _ ne f _ _).trans (e _ _)
  simp only [F.bound,Frame.holds,F.ex_ord,F.holds_both,Frame.atom,update_self,
    update_of_ne ne.symm,l,h.lt,e] at t
  exact t given

theorem later (v : Val N R O) (a : O) : ∃ b, a < b := by
  have e := h.sat _ (Axiom.law (Law.later 0 1 (by decide))) {v with ord := fun _ => a}
  simpa [F.ex_ord,Frame.holds,Frame.atom,h.lt] using e

end Good
#print axioms Good.least
#print axioms Good.bound
end OmegaY.PTO.Gap.Aux
