import OneYTruth.WeakTR.ReadHistory

/-! Verification of the full ground clause, including the strict history and the domain convention. -/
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

theorem well_placed (P : Presentation) (σ : Store) (Z : ClassName) (i : ℕ) :
    denote P (placed σ Z i) wellOrder = denote P σ wellOrder := by
  have eq₀ : ∀ (θ : Source.Form), Low θ → (∀ j, ¬ θ.free .ord j) → ∀ σ τ : Store,
      σ.num = τ.num → σ.real = τ.real → denote P σ θ = denote P τ θ := by
    intro θ t
    induction t with
    | bot => intros; rfl
    | equ | tst | bit =>
      intro _ σ τ a b
      simp [denote,equ,tst,bit,label,atom,Meaning.const,a,b]
    | occ Z i X => exact fun h => (h Z (.inl ⟨rfl,0,rfl⟩)).elim
    | imp _ _ ih jh =>
      intro e σ τ a b
      exact congrArg₂ (arr P) (ih (fun j h => e j (.inl h)) σ τ a b)
        (jh (fun j h => e j (.inr h)) σ τ a b)
    | @num p i _ ih =>
      intro e σ τ a b
      have y := ih (fun j h => e j ⟨by simp,h⟩)
      apply congrArg (universal P)
      apply familyEq
      · exact congrArg Value.fee (y σ τ a b)
      intro f x
      exact y (putN (lift f σ) i x) (putN (lift f τ) i x)
        (by simp [putN,lift,a]) (by simp [putN,lift,b])
    | @real p i _ ih =>
      intro e σ τ a b
      have y := ih (fun j h => e j ⟨by simp,h⟩)
      apply congrArg (universal P)
      apply familyEq
      · exact congrArg Value.fee (y σ τ a b)
      intro f x
      exact y (putR (lift f σ) i x) (putR (lift f τ) i x)
        (by simp [putR,lift,a]) (by simp [putR,lift,b])
  have h : ∀ j, ¬ wellOrder.free .ord j := by
    simp [wellOrder,chain,founded,edge,F.free,F.neg,F.both,F.ex,F.either,F.bot,Atom.used,
      bit,equ,tst]
  rw [eq₀ _ low_wo h (placed σ Z i) (putN σ 0 i) rfl rfl]
  apply same_num (σ:=putN σ 0 i) (τ:=σ) P low_wo _ rfl rfl
  intro j t
  change update σ.num 0 i j = σ.num j
  apply update_of_ne
  rintro rfl
  simp [wellOrder,chain,founded,edge,F.free,F.neg,F.both,F.ex,F.either,F.bot,Atom.used,
    bit,equ,tst] at t

theorem Public.rowEquation (pub : Public w a D σ φ b) (l : (row φ).shape.depth ≤ D)
    (c : Fuel a D 56 w) (u : Owns P w σ true wellOrder)
    (d : Owns P w (now P φ σ b i) false (.all .set 0 (rowEq φ))) : Win P w := by
  obtain ⟨h,_,s⟩ := row_depth l
  apply d.denyReal (pub.safe P i) c s
  intro v f t r X e q
  rw [now_map] at q
  have v₀ := pub.move (.one t)
  have u₀ := u.move pub.base h t
  apply q.iffN ((v₀.safe P i).real 0 e) r (depth_body s)
  · intro o g j m x y
    unfold Owns at x y
    rw [liftR,now_map,now_value] at x
    rw [liftR,now_map,now_body _ pub.valid] at y
    exact (v₀.move j).forward m (e.travel j) x y (u₀.travel v₀.base h j) (row_large l) h
  intro o g j m x y
  unfold Owns at x y
  rw [liftR,now_map,now_body _ pub.valid] at x
  rw [liftR,now_map,now_value] at y
  exact (v₀.move j).foldBack (m.lower (by decide)) (e.travel j) x y

theorem Public.clause (pub : Public w a D σ φ b) (l : (row φ).shape.depth ≤ D)
    (c : Fuel a D 62 w) (d : Owns P w (now P φ σ b i) false (row φ)) : Win P w := by
  apply d.deny (pub.safe P i) c l
  intro v f t r q z
  rw [now_map] at q z
  have v₀ := pub.move (.one t)
  apply z.bothN (v₀.safe P i) r (depth_right l)
  · intro o g s p x
    rw [now_map] at x
    exact history_valid ((v₀.move s).safe P i) (row_depth l).2.1 (row_large l)
      (p.lower (by decide)) x
  intro o g s p x
  rw [now_map] at x
  have u := q.travel (v₀.safe P i) (depth_left l) s
  unfold Owns at u
  rw [now_map,now,well_placed] at u
  exact (v₀.move s).rowEquation l p u x

#print axioms Public.clause

end

end Value

end Run

end OneY.WeakTR
