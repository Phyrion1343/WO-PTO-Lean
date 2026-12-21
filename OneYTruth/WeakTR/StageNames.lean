import OneYTruth.WeakTR.PublicEquation

/-! Names and prices for the two classes in the ground step clause. -/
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

def placed (σ : Store) (Z : ClassName) (i : ℕ) :=
  stage σ i Z (restrictTo (Diagram.read σ) Z i)

theorem placed_map (σ : Store) (Z : ClassName) (i f) :
    lift f (placed σ Z i) = placed (lift f σ) (Z.map f) i := by
  have liftC (σ : Store) (i) (Z) : lift f (putC σ i Z) = putC (lift f σ) i (Z.map f) := by
    simp only [putC,lift,comp_update]
  rw [placed,placed,stage,stage,liftC,liftC,liftN,restrict_map,read_lift]

theorem placed_safe (h : Safe w a σ) (e : Z.ok w.stop) (u : Under w.word a Z.fee) (i) :
    Safe w a (placed σ Z i) := by
  have f := restrict_ok (read_ok h.1) e i
  refine ⟨⟨h.1.1,?_⟩,h.2.1,h.2.2.1,?_⟩
  · intro j
    simp only [placed,stage,putC,putN,update_apply]
    split
    · exact f
    split
    · exact e
    exact h.1.2 _
  intro j
  simp only [placed,stage,putC,putN,update_apply]
  split
  · exact ⟨⟨trivial,u.anchors⟩,max_le h.2.1 u.low⟩
  split
  · exact u
  exact h.2.2.2 _

abbrev now (P : Presentation) (φ : Source.Form) (σ : Store) (b i : ℕ) :=
  placed σ (keyClass P (widthOf φ) φ σ b) i

theorem now_map (P : Presentation) (φ : Source.Form) (σ : Store) (b i : ℕ) (f) :
    lift f (now P φ σ b i) = now P φ (lift f σ) (f b) i := by
  rw [now,placed_map,key_map]

theorem Public.safe (pub : Public w a D σ φ b) (P : Presentation) (i) :
    Safe w a (now P φ σ b i) :=
  placed_safe pub.base (key_ok pub.base.1 pub.tier.reach.lt _ _ _)
    ⟨pub.reaches,full_lt pub.reaches⟩ i

theorem now_value (P : Presentation) (φ : Source.Form) (σ : Store) (b i : ℕ)
    (X : RealName) : denote P (putR (now P φ σ b i) 0 X) (occ 1 0 0) =
      leafValue P (widthOf φ) φ σ b i X := by
  simp only [denote,occ,label,atom,putR,now,placed,stage,putC,putN,update_self,
    update_of_ne (by decide : (1 : ℕ) ≠ 0)]; rfl

theorem now_body (P : Presentation) (l : Body φ) (σ : Store) (b i : ℕ) (X : RealName) :
    denote P (putR (now P φ σ b i) 0 X) (inside φ) =
      piece P (widthOf φ) φ σ b i X :=
  stage_value l _ _ _ _ _

theorem iff_depth (h : (φ.iff ψ).shape.depth ≤ D) :
    φ.shape.depth ≤ D ∧ ψ.shape.depth ≤ D :=
  ⟨depth_left (both_depth h).1,depth_right (both_depth h).1⟩

abbrev rowEq (φ : Source.Form) := (occ 1 0 0).iff (inside φ)

theorem row_depth (h : (row φ).shape.depth ≤ D) :
    wellOrder.shape.depth ≤ D ∧ history.shape.depth ≤ D ∧
      (F.all .set 0 (rowEq φ)).shape.depth ≤ D :=
  ⟨depth_left h,both_depth (depth_right h)⟩

theorem row_large (h : (row φ).shape.depth ≤ D) : 6 ≤ D :=
  (show 6 ≤ wellOrder.shape.depth by decide).trans (row_depth h).1

#print axioms Public.safe
#print axioms now_value

end

end Value

end Run

end OneY.WeakTR
