import OneYTruth.Gap.RowDigits

/-!
# Bounded queries over a represented table on a closed old segment

The same table gives the ordinal difference projections and the edge
reals for every closed old segment. No set of all these reals is used.
-/
namespace OmegaY.PTO.Gap.Thin.RowMatrix
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull EdgeCode Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U : Type} {V : ℕ → U → U → Prop}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}
    {T : Fin (r+1) → U} {R : InternalHull.Rel k (r+1) (Axis H)}
    {E : Axis H} {e : Num V ≃ Set.Iic E} {g : U}

def check (k j : ℕ) (V : ℕ → U → U → Prop) (σ : ℕ → U) :=
  σ 10 = σ (sl j) ∧ ∃ τ, Vary (digits k) σ τ V ∧
    (∀ m : Fin k, Decode V (τ 1) (τ 16) (τ 17) (τ 18) (τ (sl 0)) (τ (sl m.val + 3))
      (τ 11) (τ (var m))) ∧
    ∃ u, Mem V u (τ 16) ∧ Graph.Entry V (τ 17) (τ 12) u ∧
    ∃ v, Mem V v (τ 16) ∧ Graph.Entry V (τ 17) (τ 13) v ∧
      Row k j 20 21 V (update (update τ 20 u) 21 v)

theorem check_small (k j : ℕ) : Small V (check k j V) := by
  have x := Small.entry (V := V) (i := 17) (j := 12) (k := 20)
    (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
  have y := Small.entry (V := V) (i := 17) (j := 13) (k := 21)
    (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
  have a := Small.ex (i := 21) (j := 16) (by decide) (by decide) (by decide)
    (y.and (row_small k j 20 21 (by decide) (by decide)))
  have b := Small.ex (i := 20) (j := 16) (by decide) (by decide) (by decide) (x.and a)
  have d := Small.all (V := V) (fun m : Fin k => decode_small m)
  apply ((Small.eq (i := 10) (j := sl j) (by decide) (by unfold sl; omega)).and
    ((d.and b).vary (digits k) high)).congr
  simp (disch := decide) only [check,update_of_ne,update_self,implies_true]

theorem label_iff (hi : E < a H) (list : Lists H g e) (x : Num V) (u : U) :
    Mem V u H.height ∧ Graph.Entry V g x.val u ↔ (e x).val.val = u := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨y,ly,rfl⟩ := ((chart H).old _).mp l
    exact congrArg Axis.val ((list x y ly).mp h)
  rintro rfl
  have l := (e x).property.trans_lt hi
  exact ⟨l,(list _ _ l).mpr rfl⟩

theorem endpoints (j : Fin (r+1)) (q : Key k (Axis H)) (rep : Represents H A T R)
    (low : ∀ m, ValidDigit H (q m)) (hi : E < a H) (list : Lists H g e)
    (x y : Num V) (τ : ℕ → U) (t : Assigned A T τ) (a₁ : τ 16 = H.height)
    (a₂ : τ 17 = g) (a₃ : τ 12 = x.val) (a₄ : τ 13 = y.val)
    (val : ∀ m, τ (var m) = mark H (q m)) :
    (∃ u, Mem V u (τ 16) ∧ Graph.Entry V (τ 17) (τ 12) u ∧
      ∃ v, Mem V v (τ 16) ∧ Graph.Entry V (τ 17) (τ 13) v ∧
      Row k j.val 20 21 V (update (update τ 20 u) 21 v)) ↔
      R (InternalHull.Price j q) (e x).val (e y).val := by
  simp only [a₁,a₂,a₃,a₄,← and_assoc,label_iff hi list,exists_eq_left']
  apply read_row ((t.up (i := 20) (by decide) _).up (i := 21) (by decide) _) rep j q
    _ _ ((e x).property.trans_lt hi) low
  · simp
  · simp
  intro i
  rw [update_of_ne (by unfold var sl; omega),update_of_ne (by unfold var sl; omega),val]

variable [LinearOrder (Num V)] (h : KeyDecode.Numbers A)

theorem check_iff (rep : Represents H A T R)
    (hi : E < a H) (list : Lists H g e) (j : Fin (r+1)) (l q x y : Num V)
    (σ : ℕ → U) (ass : Assigned A T σ) (w : σ 1 = H.omega)
    (ha : σ 16 = H.height) (hg : σ 17 = g) (s : Unary V (σ 18) A.S)
    (ok : DigitBound H (σ 19)) (D : ∀ m : Fin k,
      Unary V (σ (sl m.val+3)) (fun v => TupleCode.Digit A v (Sentence.num A m.val)))
    (a₀ : σ 10 = l.val) (a₁ : σ 11 = q.val) (a₂ : σ 12 = x.val) (a₃ : σ 13 = y.val) :
    check k j.val V σ ↔ l = Sentence.num A j.val ∧
      R (InternalHull.Price j (toLex fun i => h.coord e
        (TupleCode.Digit A q (Sentence.num A i.val)))) (e x).val (e y).val := by
  let p : Key k (Axis H) := toLex fun i => h.coord e (TupleCode.Digit A q (Sentence.num A i.val))
  have low (m : Fin k) : ValidDigit H (p m) := coord_valid h e hi _
  have read (τ : ℕ → U) (v : Vary (digits k) σ τ V) (m : Fin k) :
      Decode V (τ 1) (τ 16) (τ 17) (τ 18) (τ (sl 0)) (τ (sl m.val + 3))
        (τ 11) (τ (var m)) ↔ τ (var m) = mark H (p m) := by
    rw [v.low 1 (by decide),v.low 16 (by decide),v.low 17 (by decide),v.low 18 (by decide),
      v.num,v.other _ 3 (.inr rfl),v.low 11 (by decide),w,ha,hg,ass.num,a₁]
    exact decode_iff h hi list s _ (D m) q _
  have endp (τ : ℕ → U) (v : Vary (digits k) σ τ V) :=
    endpoints j p rep low hi list x y τ (ass.vary v)
      ((v.low 16 (by decide)).trans ha) ((v.low 17 (by decide)).trans hg)
      ((v.low 12 (by decide)).trans a₂) ((v.low 13 (by decide)).trans a₃)
  unfold check
  rw [a₀,ass.num,num,Subtype.val_inj]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨τ,v,d,t⟩
    exact (endp τ v (fun m => (read τ v m).mp (d m))).mp t
  intro t
  obtain ⟨τ,v,b⟩ := fill σ (fun m => mark H (p m)) (fun m => mem_digit ok (low m))
  exact ⟨τ,v,fun m => (read τ v m).mpr (b m),(endp τ v b).mpr t⟩

theorem demand_iff (l q x y : Num V) :
    Rows.demand h R e l q x y ↔ ∃ j : Fin (r+1), l = Sentence.num A j.val ∧
      R (InternalHull.Price j (toLex fun i => h.coord e
        (TupleCode.Digit A q (Sentence.num A i.val)))) (e x).val (e y).val := by
  constructor
  · rintro ⟨m,g⟩
    let u : Ix (Sentence.num A (r+1)) := ⟨l,m⟩
    exact ⟨(h.slots _).symm u,congrArg Subtype.val ((h.slots _).apply_symm_apply u).symm,g⟩
  rintro ⟨j,rfl,g⟩
  have t := h.numerals j.isLt
  have eq : (h.slots _).symm ⟨Sentence.num A j.val,t⟩ = j :=
    (h.slots _).symm_apply_apply j
  refine ⟨t,?_⟩
  rw [eq]
  exact g

omit [LinearOrder (Num V)] in
theorem query_env {D : ℕ → U} {s b : U} (A : Raw (Tests V)) (T : Fin (r+1) → U)
    (H : HeadData V) (g : U) :
    ∃ σ : ℕ → U, ∀ τ : ℕ → U, (∀ i, 16 ≤ i → τ i = σ i) →
      Assigned A T τ ∧ τ 16 = H.height ∧ τ 17 = g ∧ τ 18 = s ∧ τ 19 = b ∧
      ∀ m, τ (sl m+3) = D m := by
  let env := fun n => if n = 16 then H.height else if n = 17 then g else
    if n = 18 then s else if n = 19 then b else D ((n-40)/4)
  refine ⟨setup A T env,fun τ eq => ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · refine ⟨fun i => (eq _ (by unfold sl; omega)).trans ((assigned A T env).num i),
      fun j => (eq _ (by unfold sl; omega)).trans ((assigned A T env).table j)⟩
  · rw [eq _ (by decide)]; simp [setup,env]
  · rw [eq _ (by decide)]; simp [setup,env]
  · rw [eq _ (by decide)]; simp [setup,env]
  · rw [eq _ (by decide)]; simp [setup,env]
  intro m
  rw [eq _ (by unfold sl; omega),setup,if_neg (by unfold sl; omega),
    if_neg (by unfold sl; omega),dif_neg (by unfold sl; omega)]
  simp (disch := omega) only [env,sl,if_neg,show (40+4*m+3-40)/4 = m by omega]

omit [LinearOrder (Num V)] in
theorem bounded (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (P : PairGraph.Defines H (TupleCode.Digit A))
    (rep : Represents H A T R) (hi : E < a H) (list : Lists H g e) :
    letI := numOrder H
    EdgeCode.Bounded H (Rows.demand h R e) := by
  letI := numOrder H
  choose D hd using fun i => digit_graph P (Sentence.num A i)
  obtain ⟨s,hs⟩ := succ_graph (H := H) F h
  obtain ⟨b,ok⟩ := digit_bound H
  obtain ⟨σ,init⟩ := query_env (D := fun i => (D i).val) (s := s.val) (b := b) A T H g
  obtain ⟨p,m,n,t⟩ := Small.any fun j : Fin (r+1) => check_small (V := V) k j.val
  refine ⟨p,m,n,σ,fun τ eq w l q x y a₀ a₁ a₂ a₃ => ?_⟩
  obtain ⟨ass,ha,hg,u,v,d⟩ := init τ eq
  rw [t,demand_iff]
  apply exists_congr
  intro j
  exact check_iff h rep hi list j l q x y τ ass w ha hg
    (u.symm ▸ hs) (v.symm ▸ ok) (fun m => (d m.val).symm ▸ hd m.val) a₀ a₁ a₂ a₃

section Assemble
omit [LinearOrder (Num V)]

/-- After fixing a single represented table, the graph of the search
evaluation is independent of the chosen endpoint enumeration. -/
noncomputable def series (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (d : letI := numOrder H; ∀ n : Num V, InternalHull.Diagram k (r+1) n → Prop)
    (rep : Represents H A T R)
    (rows : letI := numOrder H; InternalHull.Rows (TupleCode.language H d) R (a H))
    (search : letI := numOrder H; Search (TupleCode.language H d) R (a H))
    (build : letI := numOrder H
             ∀ z, z < a H → ∃ f, Graph.OnDomain V f H.omega ∧
               (∀ i y, Graph.Entry V f i y → Mem V y H.height) ∧
               Evaluation search z ((chart H).range f))
    (sep : letI := numOrder H
           ∀ n (f : Tuple n (Axis H)), TupleCode.Coded H n f → StrictMono f →
             ∀ b, b < a H → Low f b → ∀ p : Profile k (r+1) (Axis H), d n (table R b p f)) :
    Rows.Series H A h k r := by
  letI := numOrder H
  let P := TupleLookup.definitionOf H A F h.zero h.succ law mix
  refine ⟨TupleCode.language H d,R,⟨rows,search,build,fields rep rows⟩,?_⟩
  intro E _ hi g e list
  exact TupleCode.arrays F h law mix hi list d R (bounded F h P rep hi list)
    (fun n f code mono b l => sep n f code mono b (l.trans_lt hi))

end Assemble

#print axioms check_iff
#print axioms series
#print axioms bounded
end OmegaY.PTO.Gap.Thin.RowMatrix
