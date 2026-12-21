import OneYTruth.WeakTR.Bands

/-! Bounds for any subformula, including the receiver of a guarded class call. -/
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

open Source.Book

variable {Z W : ClassName}

theorem local_cost (h : 2 ≤ n) (d : Z.fee.At w.word w.stop)
    (e : Z.fee.cost w.word ≤ n) (P : Presentation) (ψ : Source.Form) (τ : Store) :
    (denote P (cover τ Z) ψ).fee.At w.word w.stop ∧
      (denote P (cover τ Z) ψ).fee.cost w.word ≤ n + 2*ψ.shape.depth := by
  induction ψ with
  | atom p =>
    cases p with
    | call j t u =>
      simp only [denote,label,atom,ClassName.grade,Price.ident,cover]
      exact ⟨d,e.trans (Nat.le_add_right _ _)⟩
    | _ =>
      simp only [denote,label,atom,Meaning.const,truth_fee,RealName.small]
      exact ⟨trivial,h.trans (Nat.le_add_right _ _)⟩
  | imp φ ψ ih jh =>
    change _ ∧ max ((denote P (cover τ Z) φ).fee.cost w.word)
      ((denote P (cover τ Z) ψ).fee.cost w.word+1)+1 ≤
      n + 2 * (max φ.shape.depth ψ.shape.depth + 1)
    exact ⟨⟨ih.1,jh.1⟩,by omega⟩
  | all s i φ ih =>
    cases s with
    | num | set =>
      change _ ∧ (denote P (cover τ Z) φ).fee.cost w.word + 1 + 1 ≤ n + 2*(φ.shape.depth+1)
      exact ⟨ih.1,by omega⟩
    | ord =>
      simp only [denote,label,Meaning.const,truth_fee]
      exact ⟨trivial,h.trans (Nat.le_add_right _ _)⟩

def contextAt (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (τ : Store) :=
  cover τ (restrictTo (Diagram.read σ) (keyClass P k φ σ a) i)

theorem context_map (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (τ : Store) (f) :
    lift f (contextAt P k φ σ a i τ) = contextAt P k φ (lift f σ) (f a) i (lift f τ) := by
  rw [contextAt,cover_map,restrict_map,key_map,contextAt,read_lift]

theorem context_ready (e : ready x σ) (l : a < x) (m : ready x τ) (P : Presentation)
    (k : ℕ) (φ : Source.Form) (i) : ready x (contextAt P k φ σ a i τ) :=
  ⟨m.1,fun _ => restrict_ok (read_ok e) (key_ok e l P k φ) i⟩

theorem params_ready (e : ready x σ) (l : X.ok x) (i) : ready x (params σ i X) := by
  refine ⟨?_,e.2⟩
  intro j
  simp only [params,putR,putN,update_apply]
  split
  · exact l
  exact e.1 _

theorem Tier.cost (h : Tier w a) (P : Presentation) (k : ℕ) (φ : Source.Form)
    (σ : Store) (i : ℕ) (τ : Store) (ψ : Source.Form) :
    (denote P (contextAt P k φ σ a i τ) ψ).fee.At w.word w.stop ∧
    (denote P (contextAt P k φ σ a i τ) ψ).fee.cost w.word ≤
      ht w.word a + 1 + 2*ψ.shape.depth :=
  local_cost ((show 2 ≤ 13 by decide).trans (h.high.le.trans (Nat.le_succ _)))
    (h.family P φ k i σ).1 (h.family P φ k i σ).2 P ψ τ

theorem Tier.piece_cost (h : Tier w a) (P : Presentation) (k : ℕ) (φ : Source.Form)
    (σ : Store) (i : ℕ) (X : RealName) (d : widthOf φ ≤ k) :
    (piece P k φ σ a i X).fee.At w.word w.stop ∧
    (recv P (piece P k φ σ a i X)).fee.cost w.word < ht w.word a+k := by
  obtain ⟨l,r⟩ := h.cost P k φ σ i (params σ i X) (inside φ)
  refine ⟨l,?_⟩
  change (denote P (contextAt P k φ σ a i (params σ i X)) (inside φ)).fee.cost w.word+1 < _
  unfold widthOf at d
  omega

theorem piece_bound (r : ready x σ) (s : X.ok x) (l : a < x) (P : Presentation)
    (k : ℕ) (φ : Source.Form) (i : ℕ) : (piece P k φ σ a i X).Bound x :=
  (label P (inside φ)).closed (context_ready r l (params_ready r s i) P k φ i)

theorem leaf_bound (r : ready x σ) (s : X.ok x) (l : a < x) (P : Presentation)
    (k : ℕ) (φ : Source.Form) (i : ℕ) : (leafValue P k φ σ a i X).Bound x := by
  intro f g d
  rw [leaf_map,leaf_map,r.agree d,d _ l,show X.map f = X.map g from RealName.sort.support s d]

#print axioms Tier.piece_cost

end

end Value

end Run

end OneY.WeakTR
