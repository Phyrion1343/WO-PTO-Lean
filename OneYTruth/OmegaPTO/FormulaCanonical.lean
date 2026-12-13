import OneYTruth.OmegaPTO.FormulaStandardPlan

/-! Certification of the actual fair run. Recover a generating fact
before using downward closure. For an endpoint the generating key
and a weaker key are both earlier than the same control. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo Keys

variable {K r n i j p q x y c u d : Nat} {A : Fair.Facts K}

theorem copy {t : Key K Nat} (good : Fair.Good r n A) (cu : c < u)
    (e : Fair.fire A i t c u j (numericKey K p) x y) (yu : y < u) :
    A j (numericKey K p) x y := by
  obtain ⟨fit,v,h,le⟩ := e
  apply good.weak _ fit le
  cases h with
  | @retain x y q e =>
    have yc : y < c := by unfold old at yu; split at yu <;> omega
    obtain ⟨_,f,xy,_⟩ := good.valid e
    have eq : mapKey (old c u) q = q := by
      funext a
      cases l : q a with
      | top => simp [mapKey,l]
      | coe z => simp [mapKey,l,old_lt ((f.2 a z l).trans_lt (xy.trans yc))]
    rwa [old_lt yc,old_lt (xy.trans yc),eq]
  | internal h _ => exact h
  | endpoint h _ => exact (yu.ne (old_cut cu)).elim

theorem recover (good : Fair.Good r n A) (cu : c < u) (un : u < n)
    (rev : ∀ j, j < n → Plan.Fixed c u (old c u j) ∧ entry d (old c u j) = j)
    (e : Fair.fire A i (numericKey K q) c u j (numericKey K p) x y) (yu : ¬y < u) :
    (Plan.Fixed c u x ∧ ∃ v w, Fits Nat.succ entry K v x ∧ Below Nat.succ entry K p v ∧
      FromOld Nat.succ entry K c u d v w ∧
        A j (numericKey K w) (entry d x) (entry d y)) ∨
    (y = u ∧ x < u ∧ entry d u = c ∧ A j (numericKey K p) x u ∧
      (j < i ∨ (j = i ∧ Earlier Nat.succ entry K p q))) := by
  obtain ⟨fit,v,h,le⟩ := e
  cases h with
  | @retain x y t e =>
    obtain ⟨_,f,xy,yn⟩ := good.valid e
    have xn := xy.trans yn
    obtain ⟨w,hw⟩ := represent t
    obtain ⟨v,hv⟩ := represent (mapKey (old c u) t)
    refine .inl ⟨(rev x xn).1,v,w,fits_nat.mpr ?_,below_nat.mpr ?_,?_,?_⟩
    · rw [hv]
      exact (fits_map_iff (old_strict c u)).mpr f
    · rwa [hv]
    · exact from_old (hw.symm ▸ f) xn (by rw [hv,hw]) rev
    · rwa [hw,(rev x xn).2,(rev y yn).2]
  | internal _ b => exact (yu b).elim
  | endpoint e early =>
    have du := (rev c (cu.trans un)).2
    rw [old_cut cu] at du
    exact .inr ⟨old_cut cu,(good.valid e).2.2.1,du,good.weak e fit le,
      early.imp_right fun k => ⟨k.1,earlier_nat.mpr (le.trans_lt k.2)⟩⟩

theorem step (K r t : Nat) : ∃ c u θ k d,
    Fire (stages K r) Nat.succ entry K t c u θ k d := by
  let s := Fair.atTime K r t
  let m := Fair.event K r t
  let c := m.c
  let u := m.u
  let n := s.n
  have cu : c < u := m.cu
  have un : u < n := m.un
  let N := n + (u - c)
  let down := fun i => if i < c then i else i - (u - c)
  obtain ⟨d,hd⟩ := entry_surj N (fun i => down i.val)
  have get (i) (l : i < N) : entry d i = down i := hd ⟨i,l⟩
  have rev (i) (l : i < n) : Plan.Fixed c u (old c u i) ∧ entry d (old c u i) = i := by
    have b : old c u i < N := by unfold old N; split <;> omega
    rw [get _ b]
    unfold Plan.Fixed down old
    split_ifs <;> omega
  obtain ⟨θ,hθ⟩ := represent m.key
  refine ⟨c,u,θ,m.i,d,cu,un,?_,?_,?_,?_,?_,?_,?_⟩
  · change s.A m.i (numericKey K θ) c u
    rw [hθ]
    exact m.ok.2.2.2
  · intro i ic
    rw [get _ (show i < N by unfold N; omega)]
    exact if_pos ic
  · intro i iu im
    change i < N at im
    change ¬entry d i < c ∧ entry d i < n
    rw [get _ im]
    unfold N at im
    unfold down
    split <;> omega
  · intro i j iu ij jm
    change j < N at jm
    rw [get _ (ij.trans jm),get _ jm]
    unfold down
    split_ifs <;> omega
  · intro i hin
    change Plan.Fixed c u (m.result.pos i) ∧ entry d (m.result.pos i) = s.pos i
    rw [m.position hin]
    exact rev _ (s.slot hin)
  · intro l p x y e yu
    exact copy (i:=m.i) (t:=m.key) s.good cu e yu
  · intro l p x y e yu
    change Fair.fire s.A m.i m.key c u l (numericKey K p) x y at e
    rw [← hθ] at e
    exact recover s.good cu un rev e yu

theorem canonical (K r : Nat) :
    Valid (stages K r) Nat.succ entry K (r+1) (Fair.Lt K r) := by
  refine ⟨rfl,?_,fun i => ⟨i,Fair.born K r i⟩,?_,?_,?_,step K r⟩
  · intro t l p x y edge
    obtain ⟨lr,fit,xy,yn⟩ := (Fair.atTime K r t).good.valid
      (q:=numericKey K p) edge
    exact ⟨lr,fits_nat.mpr fit,xy,yn⟩
  · exact fun _ _ h => not_lt.mpr ((Fair.width (K:=K) (r:=r)).monotone (not_lt.mp h))
  · exact fun t i h => (Fair.atTime K r t).slot h
  · exact fun t i j a b => (Fair.at_iff (K:=K) (r:=r) (m:=t) a b).mp

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.canonical
