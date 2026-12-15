import OneYTruth.BareGap.Cofinal
import OneYTruth.BareGap.Fetch

/-! The graph rank test in each individual recursive symbol. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Ranking
def checkAt (i : Fin (r+1)) (X x d a : ℕ) : F 0 (r+1) 3 :=
  .atom (.call i (fun _ => a) (args X x d))

def ranks (i : Fin (r+1)) : F 0 (r+1) 3 :=
  .all .num 1 (.imp (edge 0 1 0) (F.ex .ord 2 (checkAt i 0 1 1 2)))

def joined (i : Fin (r+1)) (p : F 0 (r+1) 3) : F 0 (r+1) 3 :=
  ((F.atom (.same 1 2)).imp (ranks i)).both ((F.atom (.same 1 2)).neg.imp p)

def Paired (S : Signature 0 (r+1) 3) := ∀ i, ∃ p, S.body i = joined i p
def hits (B : Frame 0 (r+1) 3 N R O) (i : Fin (r+1)) (d : O) (X : R) (a : O) (x : N) :=
  B.rel i (fun _ => a) ⟨fun _ => x,fun _ => X,fun _ => d⟩
def station (B : Frame 0 (r+1) 3 N R O) (i : Fin (r+1)) (d a : O) :=
  ∃ X x, hits B i d X a x

theorem reads {v : Val N R O} {i : Fin (r+1)} {X x d a : ℕ} :
    B.holds v (checkAt i X x d a) ↔ hits B i (v.ord d) (v.real X) (v.ord a) (v.num x) := Iff.rfl

namespace StepModel
variable [LinearOrder O] (h : StepModel B S) (first : Paired S) (i : Fin (r+1))
include h first

theorem graph (A : Raw B.test) (d : O) (X : R) (a : O) (x : N)
    (hr : atStage B S i a ⟨fun _ => x,fun _ => X,fun _ => d⟩) :
    hits B i d X a x ↔ ∀ y, B.mem (A.pair y x) X → ∃ b, b < a ∧ hits B i d X b y := by
  let u : Args 3 N R O := ⟨fun _ => x,fun _ => X,fun _ => d⟩
  let t : Keys 0 O := fun _ => a
  obtain ⟨p,m⟩ := first i
  rw [atStage,m,joined,F.holds_both,Frame.holds,Frame.holds] at hr
  have eq : (B.mask i t).holds (u.put t) (.atom (.same 1 2)) := (h.o d d).mpr rfl
  have e := hr.trans (and_iff_left (fun (l : ¬ (B.mask i t).holds (u.put t)
    (.atom (.same 1 2))) => (l eq).elim))
  refine e.trans ((imp_iff_right eq).trans ?_)
  rw [ranks,Frame.holds]
  refine forall_congr' fun y => ?_
  rw [Frame.holds,read_edge (B:=B.mask i t) A,F.ex_ord]
  refine imp_congr ?_ (exists_congr fun b => ?_)
  · simp [Frame.mask,u,Args.put]
  rw [reads,hits,h.mask_eq]
  simp [u,Args.put,hits]

theorem out (A : Raw B.test) (d : O) (X : R) (a : O) (x : N)
    (p : hits B i d X a x) :
    ∀ y, B.mem (A.pair y x) X → ∃ b, b < a ∧ hits B i d X b y :=
  (h.graph first i A d X a x (h.recursion i a ⟨_,p⟩ _)).mp p

theorem above (A : Raw B.test) (d : O) (X : R) (a : O) (x : N)
    (p : ∀ y, B.mem (A.pair y x) X → ∃ b, b < a ∧ hits B i d X b y) :
    ∃ c, a < c ∧ hits B i d X c x := by
  obtain ⟨c,l,e⟩ := h.cofinal i a ⟨fun _ => x,fun _ => X,fun _ => d⟩
  refine ⟨c,l,(h.graph first i A d X c x e).mpr ?_⟩
  intro y v
  obtain ⟨b,k,t⟩ := p y v
  exact ⟨b,k.trans l,t⟩

end StepModel

end OmegaY.PTO.Gap.Aux.Joint.Sparse
