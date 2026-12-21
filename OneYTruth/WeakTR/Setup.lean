import OneYTruth.WeakTR.Countermodel

/-! Supplying finite hypotheses from the initial chain. The proof fixes the stock before any query. -/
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

variable {L : List Entry}

theorem rising {s : ZeroY.Expr} (r : Ready s L f N) (l : i ≤ N) :
    ht s (f i) = ht s (f 0) + i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [r.rising i l,ih (Nat.le_of_succ_le l)]; rfl

theorem funded (r : Ready w.word L f N) (e : 2*D+3 < N) (n : ℕ) :
    Fuel (f 0) D n w := by
  have a := r.access 0 (2*D+3) (by omega) e.le
  have b := r.access (2*D+3) N e le_rfl
  have h : w.stop = f N := r.lastEq
  unfold Fuel Reserve
  right
  rw [h]
  refine ⟨_,r.ones _ e.le,?_,?_⟩
  · exact (offset_at w.word (f 0) (2*D+2) _).mpr a
  change anc w.word ((offset (f 0) (2*D+3)).cost w.word) _ _
  rw [offset_cost,← rising r e.le]; exact b

def emptyStore (P : Presentation) (i : ℕ) : Store :=
  ⟨fun _ => i,fun _ => RealName.outside,fun _ => ClassName.empty P⟩

theorem emptySafe (P : Presentation) (r : Ready w.word L f N) (e : 0 < N) (i : ℕ) :
    Safe w (f 0) (emptyStore P i) := by
  have b := r.height 0 e.le
  refine ⟨⟨fun _ => RealName.present _,?_⟩,by omega,?_,?_⟩
  · intro j f g _
    rfl
  · unfold World.stop
    rw [r.lastEq]; exact r.access _ _ e le_rfl
  intro j
  exact ⟨trivial,(show 2 ≤ ht w.word (f 0) by omega)⟩

def Last (P : Presentation) (H : Sheet) (D n : ℕ) :=
  ∀ {w a σ}, Safe w a σ → Fuel a D n w → Initial w σ → Holds P w σ H → Win P w

def PreparedFor (P : Presentation) (H : Sheet) (n d : ℕ) :=
  ∃ D M N : ℕ, d ≤ D ∧ ∀ (w : World) (L : List Entry) f, L.length = M →
    Ready w.word L f N → ∀ i ∈ w.known, Last P H D n → Win P w

theorem emptyPrepared (P : Presentation) (n d : ℕ) : PreparedFor P [] n d := by
  refine ⟨d,0,2*d+4,le_rfl,?_⟩
  intro w L f _ r i e h
  exact h (emptySafe P r (Nat.succ_pos _) i) (funded r (Nat.lt_succ_self _) n)
    ⟨rfl,e⟩ (by simp [Holds])

theorem perProof (h : proves false P)
    (install : ∀ H, Listed H → ∀ n d, PreparedFor P H n d) : P.otp < rho point := by
  obtain ⟨H,n,d,l,g⟩ := finite_upper h
  obtain ⟨D,M,N,x,r⟩ := install H l n d
  apply sufficient P M N
  intro t L f len ready i
  exact r ⟨t.val,{i}⟩ L f len ready i (Set.mem_singleton _) (g x)

theorem upperFrom (install : ∀ P H, Listed H → ∀ n d, PreparedFor P H n d) :
    pto false ≤ rho point :=
  pto_le fun P h => (perProof h (install P)).le

#print axioms emptyPrepared
#print axioms upperFrom

end

end Value

end Run

end OneY.WeakTR
