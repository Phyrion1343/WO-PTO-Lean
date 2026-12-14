import OneYTruth.Gap.AuxMask
import OneYTruth.Gap.AuxClock

/-! Two calls suffice for a rank assignment followed by a single
simultaneous recursion. The valuation convention also pads all unused
slots with the first argument of the appropriate sort. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Joint

def clip (K m : ℕ) : Names :=
  ⟨fun i => if i < m+1 then i else 0, fun i => if i < m+1 then i else 0,
    fun i => if i < K+1+(m+1) then i else K+1⟩

theorem small (K m : ℕ) (s : Kind) (i : ℕ) :
    (clip K m).value s i < (if s = .ord then K+1+(m+1) else m+1) := by
  cases s <;> simp [clip,Val.value] <;> split <;> omega

theorem maxSymbol (p : F K 2 m) : Continuations.earlierSymbols 1 p.shape := by
  induction p with
  | atom a =>
    cases a <;> simp only [F.shape,Continuations.earlierSymbols]
    omega
  | imp _ _ a b => exact ⟨a,b⟩
  | all _ _ _ a => exact a

def signature (p : F K 2 (m+1)) : Signature K 2 (m+1) where
  body := ![Ranking.body K 1 m,p.rename (clip K m)]
  earlier i := by
    fin_cases i
    · exact Ranking.earlier K 1 m
    · exact maxSymbol _
  clean i := by
    fin_cases i
    · exact Ranking.clean K 1 m
    · exact p.rename_clean _
  closed i s x hx := by
    fin_cases i
    · exact Ranking.closed K 1 m s x hx
    · obtain ⟨j,_,e⟩ := p.rename_free (clip K m) s x hx
      exact e ▸ small K m s j

theorem padded (t : Keys K O) (a : Args (m+1) N R O) :
    (a.put t).subst (clip K m) = a.put t := by
  have n (x : ℕ) : (a.put t).num ((clip K m).num x) = (a.put t).num x := by
    by_cases l : x < m+1 <;> simp only [clip,Args.put,l,if_true,if_false,dif_pos,
      Nat.zero_lt_succ] <;> rfl
  have r (x : ℕ) : (a.put t).real ((clip K m).real x) = (a.put t).real x := by
    by_cases l : x < m+1 <;> simp only [clip,Args.put,l,if_true,if_false,dif_pos,
      Nat.zero_lt_succ] <;> rfl
  have o (x : ℕ) : (a.put t).ord ((clip K m).ord x) = (a.put t).ord x := by
    by_cases l : x < K+1+(m+1)
    · simp only [clip,if_pos l]
    simp only [clip,if_neg l,Args.put,dif_neg (show ¬x < K+1 by omega),
      dif_neg (show ¬x-(K+1) < m+1 by omega),dif_neg (lt_irrefl _),Nat.sub_self,
      dif_pos (Nat.zero_lt_succ _)]
    rfl
  unfold Val.subst
  exact (congrArg₂ (fun x y => Val.mk x y ((a.put t).ord ∘ (clip K m).ord))
    (funext n) (funext r)).trans (congrArg (Val.mk (a.put t).num (a.put t).real) (funext o))

variable {B : Frame K 2 (m+1) N R O} {p : F K 2 (m+1)} [LinearOrder O]
    (h : Good B (signature p))
include h

theorem equation (t : Keys K O) (a : Args (m+1) N R O) :
    B.rel 1 t a ↔ B.legal t ∧ (B.mask 1 t).holds (a.put t) p := by
  have e := h.recursion 1 t a
  change _ ↔ _ ∧ (B.mask 1 t).holds _ (p.rename (clip K m)) at e
  rwa [F.rename_spec,padded] at e

theorem legal (t : Keys K O) : B.legal t ↔ Monotone t := by
  constructor
  · intro g i j l
    simpa only [h.lt,h.o,le_iff_lt_or_eq] using g i j l
  intro g i j l
  simpa only [h.lt,h.o,le_iff_lt_or_eq] using g l

theorem past (u t : Keys K O) : B.earlier u t ↔ toLex u < toLex t := by
  simp only [Frame.earlier,h.lt,h.o]
  rfl

theorem read (u t : Keys K O) (a : Args (m+1) N R O) :
    (B.mask 1 t).rel 1 u a ↔ toLex u < toLex t ∧ B.rel 1 u a := by
  simp only [Frame.mask,if_true,past h]
  exact ⟨fun z => ⟨z.1.2,z.2⟩,fun z => ⟨⟨((equation h _ _).mp z.2).1,z.1⟩,z.2⟩⟩

#print axioms equation
#print axioms read
end Joint
end OmegaY.PTO.Gap.Aux
