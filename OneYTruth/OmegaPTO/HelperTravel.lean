import OneYTruth.OmegaPTO.HelperExecute
import OneYTruth.OmegaPTO.TableBound

/-! A finite travel has a uniform cost bound before choosing a mountain.
This lets us rebuild a fresh reserve once at the beginning of a finite
run. The seed child chosen by begin_seven never changes. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame Canonical Expansion Helpers
open Expansion.Dynamics (GeneratedExpr Desc)
noncomputable section

variable {A B : Mountain} {L K r n x y i : Nat} {M : Table K}
local notation "F" => (Frame.ofMountain A)
local notation "G" => (Frame.ofMountain B)
variable {D : Ledger (Frame.ofMountain A) r n M} {t : Fin (Frame.ofMountain A).width} {u : Fin (Frame.ofMountain B).width}

variable {m : Nat} {P : Table K} {e : Nat → Nat}

def CanPay (K r : Nat) : Prop :=
  ∀ {n : Nat} {M : Table K} {c a k x N : Nat} {H : Word K} {v : GeneratedExpr},
    Payment r n M c a k H → Work K r n M x (N+4) v →
    ∃ w : GeneratedExpr, Nonempty (Work K r (n+(a-c)) (fire M c a k H) (old c a x) N w) ∧
      Desc w.val v.val

theorem run_travel (g : CanPay K r) (h : Travel r n M m P e) :
    ∃ cost : Nat, ∀ {N x : Nat} {v : GeneratedExpr}, Work K r n M x (N+cost) v →
      ∃ w : GeneratedExpr, Nonempty (Work K r m P (e x) N w) ∧ Dynamics.Path v.val w.val := by
  induction h with
  | refl => exact ⟨0,fun {_ _ v} s => ⟨v,⟨s⟩,.refl _⟩⟩
  | step p =>
    refine ⟨4,?_⟩
    intro N x v s
    obtain ⟨w,q,d⟩ := g p s
    exact ⟨w,q,.of_desc d⟩
  | trans _ _ left right =>
    obtain ⟨a,fa⟩ := left
    obtain ⟨b,fb⟩ := right
    refine ⟨b+a,?_⟩
    intro N x v s
    rw [← Nat.add_assoc] at s
    obtain ⟨w,⟨q⟩,p⟩ := fa s
    obtain ⟨z,t,d⟩ := fb q
    exact ⟨z,t,p.trans d⟩

theorem simulate (g : CanPay K r) (k : 0 < K) : Seven K r := by
  obtain ⟨v,N,start,first⟩ := begin_seven k r
  refine ⟨v,N,⟨⟨Marked K r,start,?_⟩⟩,first⟩
  intro n m M P x s e mark h y l
  obtain ⟨cost,f⟩ := run_travel g h
  obtain ⟨w,⟨p⟩,d⟩ := mark.ready cost
  rw [Nat.add_comm cost 1] at p
  obtain ⟨z,⟨q⟩,path⟩ := f p
  obtain ⟨u,endmark,strict⟩ := q.reset l
  exact ⟨u,endmark,(desc_path path strict).trans d⟩

end
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.simulate

