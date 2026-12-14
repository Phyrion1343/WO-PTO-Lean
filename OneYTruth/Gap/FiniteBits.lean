import OneYTruth.Gap.RowQuery
import OneYTruth.Gap.BarePair

/-!
# Numerical storage for finite diagrams

A real of the ambient structure need not be a member of the head.
Nevertheless, on any one internal initial segment its bits are
represented by a single number. An explicit bound for fixed arity
address codes lets us use that fact at nonstandard widths.
-/
namespace OmegaY.PTO.Gap.Thin.FiniteBits
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {A : Raw (Tests V)} {k r : ℕ}

def test : Formula := .ex 4 (.and (.rel Raw.fstIndex 4 1)
  (.and (.rel Raw.sndIndex 4 2) (.rel Raw.lookupIndex 4 3)))

def form := Formula.ex 1 (.all 2 (.imp (.rel lessIndex 2 0) (iffF test (.mem 2 0))))

def Filled (A : Raw (Tests V)) (X : Num V → Prop) (n : Num V) :=
  ∃ v, ∀ i, Tests V lessIndex i n → (Digit A v i = A.zero ↔ X i)

theorem test_real (A : Raw (Tests V)) (σ : ℕ → Num V) (η : ℕ → Num V → Prop) :
    test.Real (Tests V) (Reals V) σ η ↔ Digit A (σ 1) (σ 2) = σ 3 := by
  simp (disch := decide) only [test,Real,update_self,update_of_ne,A.fst_graph,
    A.snd_graph,A.lookup_graph]
  constructor
  · rintro ⟨v,h,g,k⟩
    rw [Digit,h,g,A.pair_unpair,k]
  exact fun e => ⟨_,(A.left_pair _ _).symm,(A.right_pair _ _).symm,e.symm⟩

theorem filled (F : Frame V (fun _ => True)) (A : Raw (Tests V))
    {X : Num V → Prop} (real : Reals V X) : Reals V (Filled A X) := by
  have ar : form.arith := by simp [form,test,Formula.all,Formula.imp,iffF,arith]
  have sep := F.separate ar 0 (fun _ => A.zero) (fun _ => X) (fun _ => real)
  have eq : (fun i => form.Real (Tests V) (Reals V)
      (update (fun _ => A.zero) 0 i) (fun _ => X)) = Filled A X := by
    funext i
    apply propext
    simp (disch := decide) only [form,Filled,Real,real_all,real_imp,real_iffF,test_real A,
      update_self,update_of_ne]
  rwa [eq] at sep

variable [LinearOrder (Num V)] (h : KeyDecode.Numbers A)

include h in
theorem encode (F : Frame V (fun _ => True)) {X : Num V → Prop} (real : Reals V X)
    (n : Num V) : ∃ v, ∀ i, i < n → (Digit A v i = A.zero ↔ X i) := by
  have all : ∀ j, Filled A X j := by
    apply F.induction _ (filled F A real)
    intro j prev
    rcases h.pred j with rfl|⟨t,rfl⟩
    · exact ⟨A.zero,fun i l => (h.zero i l).elim⟩
    obtain ⟨v,e⟩ := prev t ((h.agree _ _).mpr (h.step _))
    have pick : ∃ x, x = A.zero ↔ X t := by
      by_cases b : X t
      · exact ⟨A.zero,iff_of_true rfl b⟩
      exact ⟨A.S A.zero,iff_of_false (h.ne_zero _) b⟩
    obtain ⟨x,a⟩ := pick
    obtain ⟨u,b,c⟩ := A.append v t x
    refine ⟨u,fun i l => ?_⟩
    rcases ((h.lt_succ _ _).mp ((h.agree _ _).mp l)).lt_or_eq with low|rfl
    · have lt := (h.agree _ _).mpr low
      rw [Digit,c _ lt]
      exact e i lt
    rw [Digit,b]
    exact a
  obtain ⟨v,l⟩ := all n
  exact ⟨v,fun i lt => l i ((h.agree _ _).mpr lt)⟩

def BoundedPair (A : Raw (Tests V)) :=
  ∀ n, ∃ b, ∀ x y, x < n → y < n → A.pair x y < b

omit [LinearOrder (Num V)] in
theorem pair_bound (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A) :
    letI := numOrder H
    BoundedPair A := by
  letI := numOrder H
  let N : BareNumbers.Naturals H := ⟨A.zero,A.S,OldInduction.ozero H F A h.zero,
    OldInduction.osucc H F A h.succ,fun x m => h.zero x ((F.order _ _).mp m),
    fun i j => ((not_congr (F.order _ _)).trans (h.succ i j)).trans (F.order _ _).symm,h.pred⟩
  let B : BareNumbers.Arithmetic H N :=
    ⟨(PA.numbers A).plus,(PA.numbers A).times,(PA.numbers A).add_zero,
      (PA.numbers A).add_step,(PA.numbers A).mul_zero,(PA.numbers A).mul_step,
      ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,fun w x y u σ =>
        NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩,
      ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,fun w x y u σ =>
        NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩,
      NatPlus.plus_eq H F A h.zero h.succ mix,NatPlus.times_eq H F A h.zero h.succ mix⟩
  have co (i j : Num V) : i < j ↔ Mem V i.val j.val := Iff.rfl
  intro n
  refine ⟨BarePair.sq B n,fun x y hx hy => ?_⟩
  have eq : A.pair x y = BarePair.code B x y := by
    unfold BarePair.code
    split
    · next l => exact ((law x y).1 ((F.order _ _).mp l)).symm
    · next l => exact ((law x y).2 (fun b => l ((F.order _ _).mpr b))).symm
  rw [eq]
  exact (BarePair.code_band co B x y).2.trans_le ((BarePair.sq_strict co B).monotone
    ((BarePair.step_le co N _ _).mpr (max_lt hx hy)))

omit [LinearOrder (Num V)] in
def cons (A : Raw (Tests V)) : (k : ℕ) → (Fin k → Num V) → Num V → Num V
  | 0, _, z => z
  | k+1, f, z => A.pair (f 0) (cons A k (fun i => f i.succ) z)

omit [LinearOrder (Num V)] in
theorem at_zero (A : Raw (Tests V)) (x y : Num V) :
    Digit A (A.pair x y) (Sentence.num A 0) = x := by
  rw [Digit,TupleLookup.lookup,Sentence.num,TupleLookup.rest_zero,A.left_pair]

omit [LinearOrder (Num V)] in
theorem at_succ (A : Raw (Tests V)) (x y : Num V) (i : ℕ) :
    Digit A (A.pair x y) (Sentence.num A (i+1)) = Digit A y (Sentence.num A i) := by
  have e (n : ℕ) : TupleLookup.rest A (A.pair x y) (Sentence.num A (n+1)) =
      TupleLookup.rest A y (Sentence.num A n) := by
    induction n with
    | zero =>
      change TupleLookup.rest A _ (A.S A.zero) = TupleLookup.rest A y A.zero
      rw [TupleLookup.rest_step,TupleLookup.rest_zero,TupleLookup.rest_zero,A.right_pair]
    | succ n ih =>
      rw [Sentence.num,TupleLookup.rest_step,ih]
      rw [Sentence.num,TupleLookup.rest_step]
  rw [Digit,Digit,TupleLookup.lookup,TupleLookup.lookup,e]

omit [LinearOrder (Num V)] in
theorem cons_read (A : Raw (Tests V)) (f : Fin k → Num V) (z : Num V) (i : Fin k) :
    Digit A (cons A k f z) (Sentence.num A i.val) = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact at_zero A _ _
    | succ i => exact (at_succ A _ _ i.val).trans (ih _ _)

omit [LinearOrder (Num V)] in
theorem cons_tail (A : Raw (Tests V)) (f : Fin k → Num V) (z : Num V) (i : ℕ) :
    Digit A (cons A k f z) (Sentence.num A (k+i)) = Digit A z (Sentence.num A i) := by
  induction k with
  | zero => rw [Nat.zero_add,cons]
  | succ k ih =>
    rw [Nat.succ_add,cons,at_succ,ih]

theorem cons_bound (p : BoundedPair A) (n : Num V) (k : ℕ) :
    ∃ b, ∀ (f : Fin k → Num V) (z : Num V), (∀ i, f i < n) → z < n → cons A k f z < b := by
  induction k with
  | zero => exact ⟨n,fun _ _ _ l => l⟩
  | succ k ih =>
    obtain ⟨t,l⟩ := ih
    obtain ⟨b,d⟩ := p (max n t)
    exact ⟨b,fun f z e u => d _ _ (lt_of_lt_of_le (e 0) (le_max_left _ _))
      (lt_of_lt_of_le (l (fun i => f i.succ) _ (fun i => e _) u) (le_max_right _ _))⟩

#print axioms encode
#print axioms pair_bound
#print axioms cons_read
end OmegaY.PTO.Gap.Thin.FiniteBits
