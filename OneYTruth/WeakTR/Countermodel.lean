import OneYTruth.WeakTR.Oracle

/-! Charging a ground proof to the first query. Only its listed lower-sort hypotheses remain. -/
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

theorem answer (h : Safe w a σ) (c : Fuel a D 7 w) (e : σ.real 0 = RealName.outside)
    (y : Owns P w σ false (noMinimum (index P)))
    (b : (noMinimum (index P)).shape.depth ≤ D) : Win P w := by
  have b₁ : (progress (index P)).shape.depth ≤ D := Nat.le_of_succ_le b
  have b₂ : max (noneEarlier (index P)).shape.depth (noMember 0).shape.depth+1 ≤ D := b₁
  have b₃ : (noneEarlier (index P)).shape.depth ≤ D := by omega
  have b₄ : (noMember 0).shape.depth ≤ D := by omega
  apply Owns.denyNum (φ:=progress (index P)) y h c b
  intro v f o r i z
  have k := (h.advance o).num 0 i
  apply Owns.deny (φ:=noneEarlier (index P)) (ψ:=noMember 0) z k r b₁
  intro u g l p z₁ z₂
  have d : (lift g (putN (lift f σ) 0 i)).real 0 = RealName.outside :=
    outside_lift (σ:=putN (lift f σ) 0 i) (outside_lift e f) g
  apply Owns.deny (φ:=bit 0 0) (ψ:=F.bot) z₂ (k.advance l) p b₄
  intro t j m q u₁ _
  have d' := outside_lift d j
  exact query ((k.advance l).advance m) q d' (outside_read d' u₁)
    (z₁.move (k.advance l) b₃ m) b₃

def Initial (w : World) (σ : Store) := σ.real 0 = RealName.outside ∧ σ.num 0 ∈ w.known
theorem Initial.move (t : Initial w σ) (l : Shift w a D v f) : Initial v (lift f σ) :=
  ⟨outside_lift t.1 f,l.news t.2⟩

theorem eliminate (h : Solves P (game P) H n) (t : Short D (game P))
    (z : Short D H) (g : Safe w a σ) (c : Fuel a D (max n 7+1) w)
    (q : Initial w σ) (m : Holds P w σ H) : Win P w := by
  have x : (noMinimum (index P)).shape.depth ≤ D := t _ (List.mem_cons_of_mem _ List.mem_cons_self)
  apply Value.split (g.sub (Env.read 0)) c x
  · intro v f l r u
    apply h t z (g.advance l) (r.lower (le_max_left _ _)) _ (m.move g z l)
    have e := q.move l
    intro y a
    rcases List.mem_cons.mp a with rfl|a
    · exact outside_yes _ e.1 e.2
    obtain rfl := List.mem_singleton.mp a
    exact u
  intro v f l r u
  exact answer ((g.advance l).sub (Env.read 0)) (r.lower (le_max_right _ _))
    (q.move l).1 u x

theorem finite_upper (h : proves false P) :
    ∃ (H : Sheet) (n d : ℕ), Listed H ∧ ∀ {D}, d ≤ D → ∀ {w a σ},
      Safe w a σ → Fuel a D n w → Initial w σ → Holds P w σ H → Win P w := by
  obtain ⟨H,n,l,m⟩ := play h
  refine ⟨H,max n 7+1,max (depth (game P)) (depth H),l,?_⟩
  intro D b w a σ
  exact eliminate m ((short _).mono ((le_max_left _ _).trans b))
    ((short _).mono ((le_max_right _ _).trans b))

#print axioms answer
#print axioms finite_upper

end

end Value

end Run

end OneY.WeakTR
