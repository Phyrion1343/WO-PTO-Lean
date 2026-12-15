import OneYTruth.BareGap.Fetch

/-! Each recursive symbol serves one later block. Symbol zero also bounds graphs. The history part uses distinct auxiliary parameters. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

open Ranking
def gate : F 0 (r+1) 3 :=
  F.ex .ord 3 ((F.atom (.below 3 0)).both (pred 1 1 1 3))

theorem allowed_gate (i : Fin (r+1)) : Allowed i gate :=
  by
    apply allowed_ex _; apply allowed_both
    · trivial
    exact Fin.zero_le _

variable [LinearOrder O] (h : StepModel B S) (first : Paired S)
include h first in
theorem gate_spec (i : Fin (r+1)) (a : O) (l : v.ord 0 = a) {x : Obj A}
    (m : regular B v 1 x) :
    (B.mask i (fun _ => a)).holds v gate ↔ ∃ b, b < a ∧ Reach.fits (v.ord 1) x b := by
  obtain ⟨p,⟨e,u⟩,rfl⟩ := m
  rw [gate,F.ex_ord]
  refine exists_congr fun b => ?_
  rw [F.holds_both,Frame.holds,Frame.atom,read_pred,Reach.fits_iff h first e, u]
  simp only [update_self,update_of_ne (by decide : (0:ℕ) ≠ 3),
    update_of_ne (by decide : (1:ℕ) ≠ 3),l,Frame.mask,h.lt,reach]
  split
  · simp [h.diagonal,h.diag_prior]
  rfl

structure Codes (r : ℕ) where
  early : Script.Form 1
  active : Fin (r+1) → Script.Form 1
  step : Script.Form 1

def work (c : Codes r) (i : Fin (r+1)) : F 0 (r+1) 3 :=
  gate.both ((applyTo F.bot (c.active i)).both
    (applyTo (fetch i (applyTo F.bot c.early)) c.step))

theorem allowed_work (c : Codes r) (i : Fin (r+1)) : Allowed i (work c i) :=
  allowed_both (allowed_gate _) (allowed_both (allowed_apply (i:=i) (L:=F.bot) True.intro _)
    (allowed_apply (allowed_fetch (allowed_apply (i:=i) (L:=F.bot) True.intro _)) _))

def packet (c : Codes r) (i : Fin (r+1)) :=
  let p := (work c i).rename (clip 0 2)
  if i = 0 then dual p else p

def program (c : Codes r) : Signature 0 (r+1) 3 where
  body := packet c
  earlier i := by
    have l := F.rename_earlier _ (clip 0 2) i (allowed_work c i)
    simp only [packet]
    split
    · next e =>
      subst i
      exact allowed_both (p:=.imp (.atom (.same 1 2)) (Ranking.body 0 r 2))
        ⟨True.intro,Ranking.earlier 0 r 2⟩ ⟨⟨True.intro,True.intro⟩,l⟩
    exact l
  clean i := by
    have l := F.rename_clean (work c i) (clip 0 2)
    simp only [packet]
    split
    · simp [dual,F.both,F.neg,F.bot,F.clean,Ranking.clean,l]
    exact l
  closed i s x hx := by
    have a (t : ((work c i).rename (clip 0 2)).free s x) : x < (if s = .ord then 0+1+3 else 3) := by
      obtain ⟨j,_,e⟩ := (work c i).rename_free (clip 0 2) s x t
      exact e ▸ small 0 2 s j
    simp only [packet] at hx
    split at hx
    · simp only [dual,F.both,F.neg,F.bot,F.free,Atom.used] at hx
      by_cases z : x < (if s = .ord then 0+1+3 else 3)
      · exact z
      have n := mt a z
      have l := mt (Ranking.closed 0 r 2 s x) z
      cases s <;> simp_all
      omega
    exact a hx

theorem paired (c : Codes r) : Paired (program c) :=
  ⟨(work c 0).rename (clip 0 2),by simp [program,packet]⟩

theorem data_rule {c : Codes r} (g : StepModel B (program c))
    (i : Fin (r+1)) (n : Vec N) (m : Vec R) {d e : O} (ne : d ≠ e) (a : O) :
    B.rel i (fun _ => a) (encode n m d e) ↔
    (B.mask i (fun _ => a)).holds ((encode n m d e).put (K:=0) (fun _ => a)) (work c i) := by
  let w := (encode n m d e).put (K:=0) (fun _ => a)
  rw [g.recursion,and_iff_right (g.diagonal _)]
  change (B.mask i _).holds w (packet c i) ↔ _
  rw [packet]
  split
  · have z : ¬(B.mask i (fun _ => a)).holds w (.atom (.same 1 2)) := fun k => ne ((g.o d e).mp k)
    rw [dual,F.holds_both,Frame.holds,and_iff_right (fun f => (z f).elim),Frame.holds,F.holds_neg,
      imp_iff_right z,F.rename_spec]
    simp only [w,padded]
  rw [F.rename_spec]
  simp only [w,padded]

#print axioms data_rule
end Packed
end OmegaY.PTO.Gap.Aux.Joint
