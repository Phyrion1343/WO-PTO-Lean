import OneYTruth.BareGap.GraphTest
import OneYTruth.BareGap.Refutation

/-! A graph test and a history in every band, using the same old and active scripts. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}


open Packed
variable {v : Val N R O}

def gate (i : Fin (r+1)) : F 0 (r+1) 3 :=
  F.ex .ord 3 ((F.atom (.below 3 0)).both (checkAt i 1 1 1 3))

theorem allowed_gate (i : Fin (r+1)) : Allowed i (gate i) := by
  apply allowed_ex _; apply allowed_both
  · trivial
  exact le_rfl

variable [LinearOrder O] (h : StepModel B S) (first : Paired S)
include h first in
theorem gate_spec (i : Fin (r+1)) (a : O) (l : v.ord 0 = a) {x : Obj A}
    (m : regular B v 1 x) :
    (B.mask i (fun _ => a)).holds v (gate i) ↔ ∃ b, b < a ∧ Fit.fits i (v.ord 1) x b := by
  obtain ⟨p,⟨e,u⟩,rfl⟩ := m
  rw [gate,F.ex_ord]
  refine exists_congr fun b => ?_
  rw [F.holds_both,Frame.holds,Frame.atom,reads,Fit.fits_iff i h first e,u]
  simp only [update_self,update_of_ne (by decide : (0:ℕ) ≠ 3),
    update_of_ne (by decide : (1:ℕ) ≠ 3),l,Frame.mask,h.lt,hits,if_true,h.diagonal,h.diag_prior]
  tauto

def work (c : Codes r) (i : Fin (r+1)) : F 0 (r+1) 3 :=
  (gate i).both ((applyTo F.bot (c.active i)).both
    (applyTo (fetch i (applyTo F.bot c.early)) c.step))

theorem allowed_work (c : Codes r) (i : Fin (r+1)) : Allowed i (work c i) :=
  allowed_both (allowed_gate _) (allowed_both (allowed_apply (i:=i) (L:=F.bot) True.intro _)
    (allowed_apply (allowed_fetch (allowed_apply (i:=i) (L:=F.bot) True.intro _)) _))

def packet (c : Codes r) (i : Fin (r+1)) :=
  joined i ((work c i).rename (clip 0 2))

theorem smallRanks (i : Fin (r+1)) (s : Kind) (x : ℕ) (l : (ranks i).free s x) :
    x < (if s = .ord then 0+1+3 else 3) := by
  cases s <;> simp [ranks,Ranking.edge,checkAt,Ranking.args,F.free,F.neg,F.ex,F.both,F.bot,Atom.used] at l ⊢ <;>
    grind

def program (c : Codes r) : Signature 0 (r+1) 3 where
  body := packet c
  earlier i := by
    have l := F.rename_earlier _ (clip 0 2) i (allowed_work c i)
    have rnk : Allowed i (ranks i) := by
      simp [Allowed,ranks,checkAt,Ranking.edge,F.ex,F.both,F.neg,F.bot,F.shape,
        Continuations.earlierSymbols]
    exact allowed_both (p:=.imp (.atom (.same 1 2)) (ranks i))
      ⟨True.intro,rnk⟩ ⟨⟨True.intro,True.intro⟩,l⟩
  clean i := by
    have l := F.rename_clean (work c i) (clip 0 2)
    simp [packet,joined,F.both,F.neg,F.bot,F.clean,ranks,checkAt,Ranking.edge,F.ex,l]
  closed i s x hx := by
    have a (t : ((work c i).rename (clip 0 2)).free s x) : x < (if s = .ord then 0+1+3 else 3) := by
      obtain ⟨j,_,e⟩ := (work c i).rename_free (clip 0 2) s x t
      exact e ▸ small 0 2 s j
    simp only [packet,joined,F.both,F.neg,F.bot,F.free,Atom.used] at hx
    by_cases z : x < (if s = .ord then 0+1+3 else 3)
    · exact z
    have n := mt a z
    have l := mt (smallRanks i s x) z
    cases s <;> simp_all
    omega

theorem paired (c : Codes r) : Paired (program c) :=
  fun _ => ⟨_,rfl⟩

theorem data_rule {c : Codes r} (g : StepModel B (program c))
    (i : Fin (r+1)) (n : Vec N) (m : Vec R) {d e : O} (ne : d ≠ e) (a : O)
    (live : StepModel.active B i a) :
    B.rel i (fun _ => a) (encode n m d e) ↔
    (B.mask i (fun _ => a)).holds ((encode n m d e).put (K:=0) (fun _ => a)) (work c i) := by
  let w := (encode n m d e).put (K:=0) (fun _ => a)
  refine (g.recursion i a live _).trans ?_
  change (B.mask i _).holds w (packet c i) ↔ _
  have z : ¬(B.mask i (fun _ => a)).holds w (.atom (.same 1 2)) := fun k => ne ((g.o d e).mp k)
  rw [packet,joined,F.holds_both,Frame.holds,and_iff_right (fun f => (z f).elim),Frame.holds,F.holds_neg,
    imp_iff_right z,F.rename_spec]
  simp only [w,padded]

end OmegaY.PTO.Gap.Aux.Joint.Sparse
