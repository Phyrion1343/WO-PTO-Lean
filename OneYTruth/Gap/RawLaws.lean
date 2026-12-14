import OneYTruth.Gap.Mixed

/-!
# Arithmetic axioms from the program equations in an arbitrary number model

This direction uses the actual program schema and its fixed pairing
sentence. It does not require that the number order be standard or that
the second-order domain contain any particular real.
-/
namespace OmegaY.PTO.Gap.RawLaws
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)
open OneY.PairPTO.ACA.Second.RawSyntax

variable {N : Type} {W : ℕ → N → N → Prop} (A : Raw W)

def reading : RawSyntax.Core W where
  zero := A.zero
  S := A.S
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  z := funext fun x => funext fun y => propext ((A.zero_graph x y).trans eq_comm)
  s := funext fun x => funext fun y => propext ((A.succ_graph x y).trans eq_comm)
  u := funext fun x => funext fun y => propext ((A.lookup_graph x y).trans eq_comm)
  single c x y z e f := A.functional c x y z ((A.graph _ _ _).mp e) ((A.graph _ _ _).mp f)
  total c e x := by
    obtain ⟨y,g⟩ := A.total c e x
    exact ⟨y,(A.graph c x y).mpr g⟩

variable (lin : IsStrictTotalOrder N (W lessIndex))
    (zero : ∀ x, ¬ W lessIndex x A.zero)
    (step : ∀ i j, ¬ W lessIndex j (A.S i) ↔ W lessIndex i j)
    (pred : ∀ i, i = A.zero ∨ ∃ j, A.S j = i)

include A lin zero step pred

theorem equations (c d : Code) (ρ : ℕ → N) :
    (laws c d).Real W (fun _ => False) ρ := by
  let M := reading A
  simp only [laws,Fml.Real,basic_real,real_order M,real_coding M,real_test M,real_eval M,
    real_recurse M,real_search M]
  refine ⟨⟨M.single c,M.total _ (noSearch c),?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [M.z]
  · exact fun x y => ⟨_,(M.G.graph x y _).mp rfl⟩
  · intro x y a b h k
    exact ((M.G.graph x y _).mpr h).symm.trans ((M.G.graph x y _).mpr k)
  · refine ⟨lin.irrefl,lin.trans,?_,zero,step,pred⟩
    intro x y
    by_cases p : W lessIndex x y
    · exact .inl p
    by_cases q : W lessIndex y x
    · exact .inr (.inr q)
    exact .inr (.inl (lin.trichotomous _ _ p q))
  · exact ⟨fun a b => ⟨A.left_le a b,A.right_le a b⟩,A.append⟩
  · simp only [A.graph]
    exact A.test c
  · simp only [A.graph]
    refine ⟨fun x y => (A.pair_eq c d x y).trans ?_,A.comp_eq c d⟩
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl eq_comm)
  · simp only [A.graph]
    exact ⟨A.prec_zero c d,A.prec_succ c d⟩
  · simp only [A.graph]
    exact A.rfind_eq c

theorem raw (D : (N → Prop) → Prop) : ∀ p ∈ rawBase, Valid W D p := by
  intro p hp ρ η _
  change rawBase p at hp
  unfold rawBase at hp
  rw [hp]
  let c := Denumerable.ofNat Code (header p).unpair.1
  let d := Denumerable.ofNat Code (header p).unpair.2
  have h := sentence_pure c d
  obtain ⟨a,b⟩ := lift_pure _ h
  apply (Formula.forget_real _ a W D (fun _ => False) ρ η).mpr
  rw [b,Fml.Real]
  exact ⟨(Transfer.real_all _ _ _).mpr (fun _ => rfl),equations A lin zero step pred c d ρ⟩

theorem pa (law : PA.PairLaw A (PA.numbers A)) (D : (N → Prop) → Prop) :
    ∀ p ∈ paBase, Valid W D p := by
  rintro p (h|h)
  · exact raw A lin zero step pred D p h
  · obtain rfl := Set.mem_singleton_iff.mp h
    intro ρ η _
    obtain ⟨a,e⟩ := lift_pure _ PA.pure_pair
    apply (Formula.forget_real _ a W D (fun _ => False) ρ η).mpr
    rw [e]
    exact (PA.pair_real A _ ρ).mpr law

#print axioms equations
#print axioms pa
end OmegaY.PTO.Gap.RawLaws
