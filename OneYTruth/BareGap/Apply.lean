import OneYTruth.BareGap.Run

/-! Close a script on its two address slots and its payload. Syntactic checks are independent of the number of blocks. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

abbrev Allowed (i : Fin (r+1)) (p : F 0 (r+1) 3) :=
  Continuations.earlierSymbols i p.shape

theorem allowed_both {i : Fin (r+1)} {p q : F 0 (r+1) 3}
    (a : Allowed i p) (b : Allowed i q) : Allowed i (p.both q) := by
  simp [Allowed,F.both,F.neg,F.bot,F.shape,Continuations.earlierSymbols] at *
  exact ⟨a,b⟩

theorem allowed_ex {i : Fin (r+1)} {p : F 0 (r+1) 3}
    (a : Allowed i p) (s : Kind) (x : ℕ) : Allowed i (F.ex s x p) := by
  simp [Allowed,F.ex,F.neg,F.bot,F.shape,Continuations.earlierSymbols] at *
  exact a

theorem allowed_set {i : Fin (r+1)} {p : F 0 (r+1) 3}
    (a : Allowed i p) (x : ℕ) : Allowed i (setAt x p) := by
  apply allowed_ex _; apply allowed_ex _; apply allowed_both _ a
  apply F.rename_earlier
  simp [closed,edge,Ranking.edge,F.ex,F.both,F.neg,F.bot,F.shape,Continuations.earlierSymbols]

theorem allowed_eq (i : Fin (r+1)) : Allowed i equal := by
  simp [Allowed,equal,matchPair,edge,Ranking.edge,F.ex,F.both,F.neg,F.bot,F.shape,
    Continuations.earlierSymbols]

theorem allowed_mem (i : Fin (r+1)) : Allowed i belong := by
  apply allowed_ex _; apply allowed_both _ (F.rename_earlier _ _ _ (allowed_eq i))
  simp [Allowed,edge,Ranking.edge,F.ex,F.both,F.neg,F.bot,F.shape,Continuations.earlierSymbols]

theorem allowed_run {i : Fin (r+1)} {L : F 0 (r+1) 3} (a : Allowed i L) (q : Script.Form 1) :
    Allowed i (run L q) := by
  induction q with
  | bot => trivial
  | eq => exact F.rename_earlier _ _ _ (allowed_eq i)
  | mem => exact F.rename_earlier _ _ _ (allowed_mem i)
  | atRank => exact F.rename_earlier _ _ _ (allowed_eq i)
  | old => exact F.rename_earlier _ _ _ a
  | imp _ _ p q => exact ⟨p,q⟩
  | someSet _ _ p => exact allowed_set p _
  | someOrd _ _ p => exact allowed_set p _

def initVar (i : ℕ) :=
  if i < 2 then i else if i%2 = 0 then 2 else if i = 5 then 1 else 0

def applyTo (L : F 0 (r+1) 3) (q : Script.Form 1) :=
  (run L q).rename ⟨initVar,initVar,id⟩

theorem allowed_apply {i : Fin (r+1)} {L : F 0 (r+1) 3} (a : Allowed i L) (q : Script.Form 1) :
    Allowed i (applyTo L q) := F.rename_earlier _ _ _ (allowed_run a _)

theorem apply_spec {L : F 0 (r+1) 3} {d e : O} {x : Vec (Obj A)}
    {J : Lex (Keys 1 (Obj A)) → Obj A → Prop}
    (h : Probe B L d e ![x 0,x 1] J) (q : Script.Form 1)
    (hd : v.ord 1 = d) (he : v.ord 2 = e)
    (l : ∀ j : Fin 3, regular B v j.val (x j)) :
    B.holds v (applyTo L q) ↔
      q.eval SetTree.mem id J (fun _ => x 2) (Script.addr ![x 0,x 1]) := by
  rw [applyTo,F.rename_spec]
  refine correct h _ hd he (l 0) (l 1) ?_ ?_
  · intro j
    apply regular.sub
    rw [show initVar (ev j) = 2 by unfold ev initVar; split_ifs <;> omega]
    exact l 2
  intro j
  apply regular.sub
  match j with
  | 0 => exact l 0
  | 1 => exact l 1
  | k+2 =>
    rw [show initVar (od (k+2)) = 0 by unfold od initVar; split_ifs <;> omega]
    rw [Script.addr,dif_neg (by omega)]
    exact l 0

#print axioms apply_spec
end Packed
end OmegaY.PTO.Gap.Aux.Joint
