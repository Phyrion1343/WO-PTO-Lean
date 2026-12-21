import OneYTruth.WeakTR.TermBranch

/-! Every W⁻ proof of a recursive WO has a finite proof with only lower-sort quantifiers. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ} {Γ : Sheet}

theorem eval_row (B : Diagram) (v : Names) (p : Form) :
    B.holds v (row p) ↔
      (InternalWO B (v.real 1) (v.real 2) →
        Earlier B (v.real 1) (v.real 2) (v.ord 1) (v.num 0) (v.ord 0) ∧
        ∀ X, atStage B (v.ord 1) (v.num 0) X ↔ B.mem (v.num 0) (v.real 1) ∧
          B.holds {v with real := update v.real 0 X} p) := by
  simp [row,Frame.holds,read_wo,read_history]

theorem read_seat (σ : Env) (p : Form) (i : ℕ) :
    Env.read (seat σ p i) =
      ⟨update (Env.read σ).num 0 i,(Env.read σ).real,
        update (update (Env.read σ).ord 1 (key σ p)) 0 (name (.sectionAt σ p i))⟩ := by
  simp [seat,Env.read_put,Val.write]

theorem Branch.model (M : Branch) : Models M.term Flat.axioms := by
  intro p h
  apply (F.valid_finite _ _).mpr
  intro σ
  change Flat.Law p at h
  have a {p} (d : Flat.Law p) (l : Low p) := M.reads (Clause.basic σ d l)
  cases h with
  | arithmetic h => exact a (.arithmetic h) (.numbers _)
  | natInd => exact a .natInd (.numbers _)
  | sets i X l h => exact a (.sets i X l h) ((Low.num i (Low.iff (.bit ..) l)).exR X)
  | @recurs p l u =>
    rw [read_recursion]
    intro wo
    refine ⟨key σ p,fun i => ⟨name (.sectionAt σ p i),?_⟩⟩
    have t := M.reads (Clause.step σ i ⟨l,u⟩)
    rw [read_seat,eval_row] at t
    simp only [update_of_ne (by decide : (1 : ℕ) ≠ 0),update_self] at t
    exact t wo
  | refl => exact a (.refl _) (.equ ..)
  | symm => exact a (.symm ..) (.imp (.equ ..) (.equ ..))
  | trans => exact a (.trans ..) (.imp (.equ ..) (.imp (.equ ..) (.equ ..)))
  | test => exact a (.test ..) (.imp (.equ ..) (.imp (.equ ..) (Low.iff (.tst ..) (.tst ..))))
  | mem => exact a (.mem ..) (.imp (.equ ..) (Low.iff (.bit ..) (.bit ..)))
  | occNum => exact a (.occNum ..) (.imp (.equ ..) (Low.iff (.occ ..) (.occ ..)))

theorem grounded {P : Presentation} (h : proves false P) : Proof (target P) := by
  by_contra n
  let c : State := ⟨target P,n⟩
  obtain ⟨M,g⟩ := start c
  apply Refute.sound ((Flat.flatten _).mp h) M.term M.model Val.ident
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact M.correct _ (.numbers _) _ false ⟨c,g,List.mem_cons_self⟩

#print axioms grounded

end Book

end OneY.WeakTR.Source
