import OneYTruth.WeakTR.ReceiveAll

/-! A true predecessor can always be answered in a strictly smaller numerical word. -/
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

open Source.Book
variable {ρ : Env} {Γ H : Sheet} {S : Kind}

abbrev index (P : Presentation) := ACA.indexOf P.index

theorem outside_lift (h : σ.real i = RealName.outside) (f : ℕ → ℕ) :
    (lift f σ).real i = RealName.outside := by simp [lift,h]

theorem outside_yes (P : Presentation) (h : σ.real 0 = RealName.outside) (z : σ.num i ∈ w.known) :
    Owns P w σ true (bit i 0) := by
  change ((σ.real 0).get (σ.num i)).Has w
  rw [h]; exact z

theorem outside_read (h : σ.real 0 = RealName.outside) (z : Owns P w σ true (bit i 0)) :
    σ.num i ∈ w.known := by
  change ((σ.real 0).get (σ.num i)).Has w at z
  rw [h] at z
  exact z

theorem test_yes (h : P.lt (σ.num 1) (σ.num 0)) :
    Owns P w σ true (tst (index P) 1 0) := by
  change (Meaning.truth P (ACA.standard (index P) (σ.num 1) (σ.num 0))).Has w
  rw [index,ACA.standard_order,Meaning.truth,if_pos h]
  trivial

theorem noBottom (h : Owns P w σ true F.bot) : Win P w := by
  change (Meaning.truth P False).Has w at h
  rw [Meaning.truth,if_neg id] at h
  exact h.finish

theorem clash_member (h : Safe w a σ) (c : Fuel a D (n+1) w)
    (u : Owns P w σ true (noMember i)) (l : (noMember i).shape.depth ≤ D)
    (r : Owns P w σ true (bit i 0)) : Win P w := by
  have e : max (bit i 0).shape.depth (F.bot : Source.Form).shape.depth + 1 ≤ D := l
  apply Value.split (φ:=F.bot) h c (by omega)
  · exact fun _ _ _ _ z => noBottom z
  intro v f m _ z
  exact Owns.arrow (φ:=bit i 0) (ψ:=F.bot) (u.move h l m) (r.move h (by omega) m) z

theorem predecessor_false (h : Safe w a σ) (c : Fuel a D 2 w)
    (e : σ.real 0 = RealName.outside) (t : σ.num 1 ∈ w.known)
    (l : P.lt (σ.num 1) (σ.num 0))
    (y : Owns P w σ true (predecessor (index P)))
    (b : (predecessor (index P)).shape.depth ≤ D) : Win P w := by
  have r : max (tst (index P) 1 0).shape.depth (noMember 1).shape.depth + 1 ≤ D := b
  have u : (noMember 1).shape.depth ≤ D := by omega
  apply Value.split h c u
  · intro v f m p z
    exact clash_member (h.advance m) p z u (outside_yes P (outside_lift e f) (m.news t))
  intro v f m _ z
  exact Owns.arrow (φ:=tst (index P) 1 0) (ψ:=noMember 1) (y.move h b m) (test_yes l) z

theorem earlier_false (h : Safe w a σ) (c : Fuel a D 3 w)
    (e : σ.real 0 = RealName.outside) (t : i ∈ w.known) (l : P.lt i (σ.num 0))
    (y : Owns P w σ true (noneEarlier (index P)))
    (b : (noneEarlier (index P)).shape.depth ≤ D) : Win P w := by
  apply Owns.atNum (φ:=predecessor (index P)) y h c b i
  intro v f m p z
  apply predecessor_false ((h.advance m).num 1 i) p (outside_lift e f) _ _ z (Nat.le_of_succ_le b)
  · simpa [putN] using m.news t
  simpa [putN,lift] using l

theorem query (h : Safe w a σ) (c : Fuel a D 4 w)
    (e : σ.real 0 = RealName.outside) (t : σ.num 0 ∈ w.known)
    (y : Owns P w σ true (noneEarlier (index P)))
    (b : (noneEarlier (index P)).shape.depth ≤ D) : Win P w := by
  apply ask t
  intro j l
  obtain ⟨v,x,m,k⟩ := Reserve.space (n:=3) c (Set.subset_insert j _)
  refine ⟨v,m.step,k,?_⟩
  have d : Shift w a D v id := .inr ⟨rfl,m.second⟩
  exact earlier_false (h.advance d) m.right (outside_lift e id)
    (show j ∈ v.known by rw [k]; simp) l (y.move h b d) b

#print axioms query

end

end Value

end Run

end OneY.WeakTR
