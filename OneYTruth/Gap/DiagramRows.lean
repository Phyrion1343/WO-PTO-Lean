import OneYTruth.Gap.DiagramTable

/-!
# Separating an exact diagram from a represented table

Bounded separation in the ambient structure reads all valid numerical
addresses of the desired diagram. Restricting that real to the bounded
address range gives one internal number by arithmetic induction, so the
result is an actual finite diagram code, even for nonstandard widths.
-/
namespace OmegaY.PTO.Gap.Thin.DiagramCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {k r : ℕ}
    {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

theorem init (A : Raw (Tests V)) (T : Fin r → U) (H : HeadData V)
    (P : PairGraph.Defines H (TupleCode.Digit A))
    (n : Num V) (g : U) (b : Axis H) (p : Profile k r (Axis H)) :
    ∃ σ : ℕ → U, σ 1 = H.omega ∧
      ∀ z : Num V, Params H A T n g b z (update σ 0 z.val) ∧
        DigitBound H (update σ 0 z.val 19) ∧
        ∀ i, update σ 0 z.val (ref i) = mark H ((ofLex p).2 i) := by
  choose D hd using fun i => digit_graph P (Sentence.num A i)
  obtain ⟨w,ew⟩ := digit_bound H
  let env := fun m => if m < 40 then
      if m = 16 then H.height else if m = 17 then n.val else if m = 18 then g else
      if m = 19 then w else if m = 22 then b.val else H.omega
    else if (m-40)%4 = 3 then (D ((m-40)/4)).val else
      if h : (m-40)/4-k < k then mark H ((ofLex p).2 ⟨_,h⟩) else H.height
  let σ := setup A T env
  have read (m : ℕ) : σ (sl m+3) = (D m).val := by
    unfold σ setup
    rw [if_neg (by unfold sl; omega),if_neg (by unfold sl; omega),
      dif_neg (by unfold sl; omega)]
    simp (disch := omega) only [env,sl,if_neg,if_pos,show (40+4*m+3-40)/4 = m by omega]
  have val (i : Fin k) : σ (ref i) = mark H ((ofLex p).2 i) := by
    have l : (ref i-40)/4-k < k := by unfold ref sl; omega
    unfold σ setup
    rw [if_neg (by unfold ref sl; omega),if_neg (by unfold ref sl; omega),
      dif_neg (by unfold ref sl; omega)]
    unfold env
    rw [if_neg (by unfold ref sl; omega),if_neg (by unfold ref sl; omega),dif_pos l]
    exact congrArg (fun j => mark H ((ofLex p).2 j)) (Fin.ext (by
      change (ref i-40)/4-k = i.val
      unfold ref sl
      omega))
  refine ⟨σ,by simp [σ,setup,env],fun z => ⟨?_,?_,?_⟩⟩
  · refine ⟨(assigned A T env).up (by decide : 0 < 32) _,update_self _ _ _,?_,?_,?_,?_,?_,?_⟩
    all_goals try (solve | simp [σ,setup,env])
    intro m
    rw [update_of_ne (by unfold sl; omega),read]
    exact hd _
  · simpa [σ,setup,env] using ew
  · intro i
    rw [update_of_ne (by have := fresh i; omega),val]

theorem close (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R)
    (n : Num V) :
    letI := numOrder H
    ∀ f : Tuple n (Axis H), TupleCode.Coded H n f → ∀ b : Axis H, b < a H →
      ∀ p : Profile k r (Axis H), Coded A n (table R b p f) := by
  letI := numOrder H
  intro f code b lt p
  have low := TupleCode.below code
  obtain ⟨g,dom,graph⟩ := code
  let P := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨σ,w,read⟩ := init A T H P n g.val b p
  obtain ⟨φ,m,q,spec⟩ := hits_small p
  obtain ⟨u,a₀⟩ := separate H φ m q σ
  rw [w] at a₀
  have ok : RealObj V u := fun z l => (H.numbers _).mpr ((a₀ z).mp l).1
  have data : Reals V (Reduct.read V u) := ⟨u,ok,rfl⟩
  have iff (j : Fin r) (t : Form k n) (i : Ix n) (y : Option (Ix n)) :
      Reduct.read V u (addr A j t i y) ↔
      (y ≠ none ∨ InternalHull.Price j (value t f) < p) ∧
        R (InternalHull.Price j (value t f)) (f i) (pt f b y) := by
    let z := addr A j t i y
    obtain ⟨c,d,e⟩ := read z
    exact (a₀ _).trans ((and_iff_right ((H.numbers _).mp z.property)).trans
      ((spec _).trans (hits_iff h dom graph rep low lt j t i y c d e)))
  have size := FiniteBits.pair_bound F h law mix
  obtain ⟨m,bd⟩ := bound h size n k r
  obtain ⟨v,hv⟩ := FiniteBits.encode h F data m
  refine ⟨v,?_,?_⟩
  · intro j t x y
    exact ((hv _ (bd j t x _)).trans (iff j t x (some y))).trans
      (and_iff_right (Or.inl (Option.some_ne_none _)))
  intro j t x
  apply ((hv _ (bd j t x _)).trans (iff j t x none)).trans
  simp [table,pt]

noncomputable def language (H : HeadData V) (A : Raw (Tests V)) (k r : ℕ) :
    letI := numOrder H
    InternalHull.Syntax (Num V) (Axis H) k r :=
  letI := numOrder H
  TupleCode.language H (Coded A)

section Series
variable {T : Fin (r+1) → U} {R : InternalHull.Rel k (r+1) (Axis H)}

noncomputable def series (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R)
    (rows : letI := numOrder H; InternalHull.Rows (language H A k (r+1)) R (a H))
    (search : letI := numOrder H; Search (language H A k (r+1)) R (a H))
    (build : letI := numOrder H
             ∀ z, z < a H → ∃ f, Graph.OnDomain V f H.omega ∧
               (∀ i y, Graph.Entry V f i y → Mem V y H.height) ∧
               Evaluation search z ((chart H).range f)) :
    Rows.Series H A h k r := by
  letI := numOrder H
  exact RowMatrix.series F h law mix (Coded A) rep rows search build
    (fun n f c _ b l _ p => close F h law mix rep n f c b l p)

end Series
#print axioms init
#print axioms close
#print axioms series
end OmegaY.PTO.Gap.Thin.DiagramCode
