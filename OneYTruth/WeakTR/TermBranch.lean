import OneYTruth.WeakTR.GroundProof

/-! The term model reads only the ground atoms actually asserted by the branch. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ} {Γ : Sheet}

namespace Branch
variable (M : Branch)

def has (d : Bool) (σ : Env) (p : Form) :=
  ∃ c ∈ M.states, (⟨d,σ,p⟩ : Line) ∈ c.ctx

def positive (a : Atom 0 1 1) :=
  ∃ σ b, M.has true σ (.atom b) ∧ b.ground (Env.read σ) = a

def term : Diagram where
  eqN x y := M.positive (.numEq x y)
  test i x y := M.positive (.test i x y)
  mem x X := M.positive (.mem x X)
  eqO x y := M.positive (.same x y)
  lt x y := M.positive (.below x y)
  rel i u a := M.positive (.call i u a)

theorem sign {d} {a : Atom 0 1 1} (m : M.has d σ (.atom a)) :
    Signed d (M.positive (a.ground (Env.read σ))) := by
  cases d with
  | true => exact ⟨σ,a,m,rfl⟩
  | false =>
    rintro ⟨τ,b,⟨u,w,i⟩,z⟩
    obtain ⟨c,g,j⟩ := m
    obtain ⟨e,_,l,k⟩ := M.common c g u w
    apply e.ok
    apply Proof.close
    rintro ⟨B,v,t⟩
    have a₁ := neg.mp (t _ _ _ ((show c.ctx ⊆ e.ctx from l) j))
    have a₂ := pos.mp (t _ _ _ ((show u.ctx ⊆ e.ctx from k) i))
    rw [← Atom.realize,z,Atom.realize] at a₂
    exact a₁ a₂

theorem atom {d} {a : Atom 0 1 1} (h : Low (.atom a)) (m : M.has d σ (.atom a)) :
    Signed d (M.term.atom (Env.read σ) a) := by
  have t := M.sign m
  cases h with
  | bot =>
    cases d with
    | false => exact id
    | true =>
      obtain ⟨c,_,j⟩ := m
      apply False.elim
      apply c.ok
      apply Proof.close
      rintro ⟨B,v,f⟩
      exact f _ _ _ j
  | _ => exact t

theorem follow {d} (h : M.has d σ p) (y : ℕ) :
    ∃ c ∈ M.states, done c.ctx y ⟨d,σ,p⟩ := by
  obtain ⟨e,u,m⟩ := M.full (.expand ⟨d,σ,p⟩ y)
  refine ⟨e,u,?_⟩
  rcases m with a|a
  · obtain ⟨c,g,j⟩ := h
    obtain ⟨z,_,l,r⟩ := M.common c g e u
    exact (a z r ((show c.ctx ⊆ z.ctx from l) j)).elim
  exact a

theorem correct (p : Form) (l : Low p) (σ : Env) (d : Bool) (h : M.has d σ p) :
    Signed d (M.term.holds (Env.read σ) p) := by
  induction p generalizing σ d with
  | atom a => exact M.atom l h
  | imp p q left right =>
    obtain ⟨c,g,i⟩ := M.follow h 0
    cases l with
    | imp lp lq =>
      rw [Frame.holds]
      cases d with
      | true =>
        rcases i with i|i
        · exact pos.mpr fun t => (neg.mp (left lp _ false ⟨c,g,i⟩) t).elim
        · exact pos.mpr fun _ => pos.mp (right lq _ true ⟨c,g,i⟩)
      | false =>
        obtain ⟨i,j⟩ := i
        exact neg.mpr fun t => neg.mp (right lq _ false ⟨c,g,j⟩) (t (pos.mp (left lp _ true ⟨c,g,i⟩)))
  | all s x p ih =>
    have lp : Low p := by cases l <;> assumption
    cases d with
    | true =>
      rw [pos,Frame.all_names]
      intro y
      obtain ⟨c,g,i⟩ := M.follow h y
      rw [← Env.read_put]
      exact ih lp _ true ⟨c,g,i⟩
    | false =>
      rw [neg,Frame.all_names]
      intro t
      obtain ⟨c,g,i⟩ := M.follow h 0
      exact neg.mp (ih lp (seatPick σ s x p) false ⟨c,g,i⟩)
        (by rw [seatPick,Env.read_put]; exact t _)

theorem reads (h : Clause σ p) : M.term.holds (Env.read σ) p := by
  obtain ⟨c,g,i⟩ := M.full (.collect σ p)
  exact pos.mp (M.correct p h.low _ true ⟨c,g,i h⟩)

end Branch

#print axioms Branch.reads

end Book

end OneY.WeakTR.Source
