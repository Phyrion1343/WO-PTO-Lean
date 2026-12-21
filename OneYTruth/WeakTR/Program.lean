import OneYTruth.WeakTR.Spectrum
import OneYTruth.WeakTR.Paths

/-! One primitive recursive family presents the exact KB orders, with no extra padding points. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

open OneYTruth.WellOrdering (expansion_wellFounded)
open Calibration
namespace History

def start (m n : ℕ) := expand (term m).val n

theorem available (m n : ℕ) : tree.enabled (term m).val n := by
  change (expand theta m).values ≠ []
  apply List.length_pos_iff.mp
  rw [theta_width]
  omega

noncomputable def read (m : ℕ) : ℕ → tree.Node (term m).val
  | 0 => tree.root _
  | i+1 =>
    let z := tree.read (start m) i
    ⟨z.1 :: z.2,available _ _,tree.legal_read (start m) i⟩

noncomputable def write (m : ℕ) (p : tree.Node (term m).val) : ℕ :=
  match p.val with
  | [] => 0
  | i::q => KB.Code.pack (tree.legal (start m)) (i,q) + 1

theorem write_read (m i : ℕ) : write m (read m i) = i := by
  cases i with
  | zero => rfl
  | succ i => exact congrArg Nat.succ (KB.Code.pack_unpack (tree.legal (start m)) i)

theorem read_write (m : ℕ) (p : tree.Node (term m).val) : read m (write m p) = p := by
  rcases p with ⟨_|⟨i,q⟩,h⟩
  · rfl
  have l : tree.legal (start m) (i,q) := h.2
  apply Subtype.ext
  have e : tree.read (start m) (KB.Code.pack _ (i,q)) = (i,q) := KB.Code.unpack_pack _ _ l
  simp only [write,read,e]

noncomputable def lt (m i j : ℕ) := KB.Before (read m i).val (read m j).val

noncomputable def iso (m : ℕ) : lt m ≃r tree.before (term m).val :=
  ⟨⟨read m,write m,write_read m,read_write m⟩,Iff.rfl⟩

theorem order (m : ℕ) : IsWellOrder ℕ (lt m) := by
  letI := tree.order (expansion_wellFounded.apply (term m).val)
  exact (iso m).toRelEmbedding.isWellOrder

theorem start_pr : Primrec₂ (fun m i => (start m i).values) := by
  apply Primrec₂.mk
  exact Chart.child_pr (s:=fun z : ℕ × ℕ => (term z.1).val) (i:=Prod.snd)
    (Chart.term_pr.comp Primrec.fst) Primrec.snd

theorem legal_pr : PrimrecRel (fun m => tree.legal (start m)) := by
  exact Chart.valid_pr (s:=fun z : ℕ × KB.Code.Data => start z.1 z.2.1) (p:=fun z => z.2.2)
    (start_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem read_pr : Primrec₂ (fun m n => (read m n).val) := by
  apply Primrec₂.mk
  let f (x : ℕ × ℕ) (i : ℕ) :=
    let z := tree.read (start x.1) i
    z.1 :: z.2
  have pr : Primrec₂ f := by
    apply Primrec₂.mk
    have a := @Primrec.fst (ℕ × ℕ) ℕ _ _
    have b := Primrec.fst.comp a
    have u : PrimrecRel (fun x : (ℕ × ℕ) × ℕ => tree.legal (start x.1.1)) := by
      exact (legal_pr.comp (b.comp Primrec.fst) Primrec.snd)
    have t := KB.Code.primrec_unpack u Primrec.snd
    exact Primrec.list_cons.comp (Primrec.fst.comp t) (Primrec.snd.comp t)
  apply (Primrec.nat_casesOn Primrec.snd (Primrec.const []) pr).of_eq
  rintro ⟨m,_|i⟩ <;> rfl

theorem uniform : Presentation.Uniform lt :=
  KB.primrec_Before.comp (read_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (read_pr.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

noncomputable def program : ℕ → Presentation := Presentation.family lt uniform order

theorem indices : Primrec fun m => (program m).index :=
  Presentation.primrec_indices lt uniform order

theorem noSearch (m) : NoSearch (program m).index := Presentation.family_noSearch _ _ _ m

theorem type_eq (m) : (program m).otp = orderType (term m).val := by
  letI := tree.order (expansion_wellFounded.apply (term m).val)
  letI := order m
  exact (iso m).ordinalType_congr

theorem strict (m) : rho (term m) < (program m).otp := by
  rw [type_eq]
  exact cover _

theorem from_proofs {c : Bool} (h : ∀ m, Source.proves c (program m)) :
    rho point ≤ Source.pto c :=
  Source.lower_iff.mpr fun m => ⟨program m,h m,strict m⟩

#print axioms indices
#print axioms type_eq
#print axioms strict
end History

end OneY.WeakTR
