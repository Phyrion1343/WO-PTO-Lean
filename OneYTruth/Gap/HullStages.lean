import OneYTruth.Gap.HullClosure
import OneYTruth.Gap.DiagramRows

/-!
# Number-indexed demands for closing a segment

An increasing tuple has an initial segment fixed below a given old
bound. Its last member, if any, exists by internal induction. Encode
only that prefix, directly from the original graph. A whole profile
whose support fits an old endpoint is coded by an ordinary finite
number of applications of the append law.
-/
namespace OmegaY.PTO.Gap.Thin.HullClosure
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function InternalHull Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {k r : ℕ} {A : Raw (Tests V)} {u v : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic u} {R : InternalHull.Rel k r (Axis H)}

theorem prefixCode (P : PairGraph.Defines H (TupleCode.Digit A))
    (F : Frame V (fun _ => True)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (hi : u < a H) (list : Lists H g.val e) :
    letI := numOrder H
    ∀ {n : Num V} {f : Tuple n (Axis H)}, TupleCode.Coded H n f → StrictMono f →
      ∃ m c : Num V, (∀ i : Ix n, i.val < m ↔ f i < u) ∧
        ∀ i : Ix n, i.val < m → f i = (e (TupleCode.Digit A c i.val)).val := by
  letI := numOrder H
  intro n f code mono
  by_cases yes : ∃ i, f i < u
  · obtain ⟨j,lt,top⟩ := peak hi code yes
    let m := A.S j.val
    have cut (i : Ix n) : i.val < m ↔ f i < u := by
      rw [show m = _ from rfl,h.lt_succ]
      exact ⟨fun l => (mono.monotone (show i ≤ j from l)).trans_lt lt,
        fun l => mono.le_iff_le.mp (top i l)⟩
    obtain ⟨t,dom,d⟩ := code
    obtain ⟨b,hb⟩ := H.model.separate _ (TupleCode.initial_matrix P) (TupleCode.initial_fresh P)
      (TupleCode.initialEnv H m g t) (fun _ _ => False)
    have read (s : Num V) : Mem V s.val b.val ↔ TupleCode.Prefix A e t m s :=
      (hb (OldInduction.old H s)).trans ((and_iff_right (show Mem (part V)
        (OldInduction.old H s) (TupleCode.initialEnv H m g t 1) from NatPlus.mem H s)).trans
        (TupleCode.initial_real P hi list m t s))
    have adm : RealObj V b.val := fun x l =>
      (H.numbers _).mpr ((hb ⟨x,H.closed b.property l⟩).mp l).1
    have ok : Reals V (TupleCode.Prefix A e t m) :=
      ⟨b.val,adm,funext fun s => propext (read s)⟩
    have all : ∀ s, TupleCode.Prefix A e t m s := by
      apply F.induction _ ok
      intro s ih
      rcases h.pred s with rfl|⟨p,rfl⟩
      · exact ⟨A.zero,fun i l => (h.zero _ ((F.order _ _).mp l)).elim⟩
      obtain ⟨c,hc⟩ := ih p ((h.agree _ _).mpr (h.step p))
      by_cases l : p < m
      · let i : Ix n := ⟨p,((h.lt_succ _ _).mp l).trans_lt j.property⟩
        obtain ⟨x,hx⟩ := e.surjective ⟨f i,((cut i).mp l).le⟩
        obtain ⟨w,hw,old⟩ := A.append c p x
        refine ⟨w,fun y b a => ?_⟩
        rcases ((h.lt_succ p y).mp b).lt_or_eq with q|rfl
        · rw [TupleCode.Digit,old _ ((h.agree _ _).mpr q)]
          exact hc _ q a
        · rw [TupleCode.Digit,hw,hx]
          exact d i
      exact ⟨c,fun i _ b => hc i ((show i < m from b).trans_le (le_of_not_gt l)) b⟩
    obtain ⟨c,hc⟩ := all m
    exact ⟨m,c,cut,fun i l => Axis.injective (dom.single (d i) (hc i.val l l))⟩
  · have none (i : Ix n) : ¬i.val < A.zero := fun l => h.zero _ ((h.agree _ _).mpr l)
    exact ⟨A.zero,A.zero,fun i => iff_of_false (none i) (fun l => yes ⟨i,l⟩),
      fun i l => (none i l).elim⟩

theorem keyCode {N X : Type} [LinearOrder N] [LinearOrder X] {W : ℕ → N → N → Prop}
    {B : Raw W} (h : KeyDecode.Numbers B) {u : X} (e : N ≃ Set.Iic u)
    {p : Keys.Key k X} {x : X} (l : x < u) (fit : PTO.Fits p x) :
    ∃ q, (toLex fun i : Fin k => h.coord e (B.lookup (B.pair q (Sentence.num B i.val)))) = p := by
  have each (i : Fin k) : ∃ d, h.coord e d = p i := by
    have either (t : WithTop X) : t = ⊤ ∨ ∃ y, t = (y : X) := by
      cases t with
      | top => exact .inl rfl
      | coe y => exact .inr ⟨_,rfl⟩
    rcases either (p i) with ht|⟨y,hy⟩
    · exact ⟨B.zero,(h.coord_zero e).trans ht.symm⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨y,((fit.2 i y hy).trans_lt l).le⟩
    exact ⟨B.S j,(h.coord_succ e j).trans (by rw [hj,hy])⟩
  choose d hd using each
  have write (n : ℕ) (b : n ≤ k) :
      ∃ q, ∀ i : Fin k, i.val < n → B.lookup (B.pair q (Sentence.num B i.val)) = d i := by
    induction n with
    | zero => exact ⟨B.zero,fun _ l => (Nat.not_lt_zero _ l).elim⟩
    | succ n ih =>
      obtain ⟨q,w⟩ := ih (by omega)
      obtain ⟨v,hv,old⟩ := B.append q (Sentence.num B n) (d ⟨n,b⟩)
      refine ⟨v,fun i t => ?_⟩
      rcases (Nat.le_of_lt_succ t).lt_or_eq with lt|eq
      · exact (old _ ((h.agree _ _).mpr (h.numerals lt))).trans (w i lt)
      · rw [show i = ⟨n,b⟩ from Fin.ext eq]
        exact hv
  obtain ⟨q,hq⟩ := write k le_rfl
  exact ⟨q,congrArg toLex (funext fun i => by rw [hq i i.isLt]; exact hd i)⟩

def Pos (A : Raw (Tests V)) (R : InternalHull.Rel k r (Axis H))
    (e : Num V ≃ Set.Iic u) (n d m c : Num V) :
    letI := numOrder H
    Tuple n (Axis H) → Prop :=
  letI := numOrder H
  fun f => Holds (DiagramCode.language H A k r) R (DiagramCode.decode A n d) f (a H) ∧
    ∀ j : Ix n, j.val < m → f j = (e (TupleCode.Digit A c j.val)).val

def BoundPos (A : Raw (Tests V)) (R : InternalHull.Rel k r (Axis H))
    (e : Num V ≃ Set.Iic u) (n d m c : Num V) (v : Axis H) :=
  letI := numOrder H
  (∃ f, Pos A R e n d m c f) → ∃ g, Low g v ∧ Pos A R e n d m c g

noncomputable def key (h : letI := numOrder H; KeyDecode.Numbers A)
    (e : Num V ≃ Set.Iic u) (q : Num V) : Keys.Key k (Axis H) :=
  letI := numOrder H
  toLex fun i : Fin k => h.coord e (TupleCode.Digit A q (Sentence.num A i.val))

def Neg (h : letI := numOrder H; KeyDecode.Numbers A)
    (R : InternalHull.Rel k r (Axis H)) (e : Num V ≃ Set.Iic u)
    (j : Fin r) (q i m : Num V) :
    letI := numOrder H
    InternalHull.Diagram k r m → Tuple m (Axis H) → Prop :=
  letI := numOrder H
  fun D f => Failed (DiagramCode.language H A k r) R (a H) (InternalHull.Price j (key h e q))
    (e i).val D f

def BoundNeg (h : letI := numOrder H; KeyDecode.Numbers A)
    (R : InternalHull.Rel k r (Axis H)) (e : Num V ≃ Set.Iic u)
    (j : Fin r) (q i : Num V) (v : Axis H) :=
  letI := numOrder H
  (∃ m D f, Neg h R e j q i m D f) → ∃ m D g, Low g v ∧ Neg h R e j q i m D g

theorem ofBounds (P : PairGraph.Defines H (TupleCode.Digit A))
    (F : Frame V (fun _ => True)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (hi : u < a H) (list : Lists H g.val e)
    (pos : ∀ n d m c, BoundPos A R e n d m c v)
    (neg : ∀ j q i, BoundNeg h R e j q i v) :
    letI := numOrder H
    Step (DiagramCode.language H A k r) R (a H) u v := by
  letI := numOrder H
  constructor
  · intro n D f ok good
    obtain ⟨d,rfl⟩ := (DiagramCode.enumeration A n D).mp ok
    obtain ⟨m,c,cut,eq⟩ := prefixCode P F h hi list good.code good.mono
    obtain ⟨w,low,wit,p⟩ := pos n d m c ⟨f,good,eq⟩
    refine ⟨w,low,wit,fun i y b => ?_⟩
    unfold mask at b
    split at b
    · rename_i l
      exact (p i ((cut i).mpr l)).trans
        ((eq i ((cut i).mpr l)).symm.trans (Option.some.inj b))
    · contradiction
  intro p x lt fit no
  obtain ⟨i,hi⟩ := e.surjective ⟨x,lt.le⟩
  obtain ⟨q,hq⟩ := keyCode h e lt fit
  have eq : InternalHull.Price (ofLex p).1 (key h e q) = p := by
    unfold key
    rw [show (toLex fun i : Fin k => h.coord e (TupleCode.Digit A q (Sentence.num A i.val))) =
      (ofLex p).2 from hq]
    rfl
  have b := neg (ofLex p).1 q i
  unfold BoundNeg Neg at b
  rw [eq,hi] at b
  exact b (failure no)

theorem low_bound (h : letI := numOrder H; KeyDecode.Numbers A) :
    letI := numOrder H
    ∀ {n : Num V} {f : Tuple n (Axis H)}, StrictMono f → Low f (a H) →
      ∃ v, γ H < v ∧ v < a H ∧ Low f v := by
  letI := numOrder H
  intro n f mono low
  rcases h.pred n with rfl|⟨j,rfl⟩
  · obtain ⟨v,l,t⟩ := (chart H).lim _ (gamma_lt H)
    exact ⟨v,t,l,fun i => (h.zero i.val ((h.agree _ _).mpr i.property)).elim⟩
  let i : Ix (A.S j) := ⟨j,h.step j⟩
  obtain ⟨v,l,t⟩ := (chart H).lim _ (max_lt (gamma_lt H) (low i))
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp t
  exact ⟨v,l₁,l,fun p => (mono.monotone (show p ≤ i from
    (h.lt_succ _ _).mp p.property)).trans_lt l₂⟩

theorem pos_total (h : letI := numOrder H; KeyDecode.Numbers A) (n d m c : Num V) :
    ∃ v, γ H < v ∧ v < a H ∧ BoundPos A R e n d m c v := by
  letI := numOrder H
  by_cases w : ∃ f, Pos A R e n d m c f
  · obtain ⟨f,p⟩ := w
    obtain ⟨v,l,t,b⟩ := low_bound h p.1.mono p.1.low
    exact ⟨v,l,t,fun _ => ⟨f,b,p⟩⟩
  obtain ⟨v,l,t⟩ := (chart H).lim _ (gamma_lt H)
  exact ⟨v,t,l,fun b => (w b).elim⟩

theorem neg_total (h : letI := numOrder H; KeyDecode.Numbers A) (j : Fin r) (q i : Num V) :
    ∃ v, γ H < v ∧ v < a H ∧ BoundNeg h R e j q i v := by
  letI := numOrder H
  by_cases w : ∃ m D f, Neg h R e j q i m D f
  · obtain ⟨m,D,f,p⟩ := w
    obtain ⟨v,l,t,b⟩ := low_bound h p.2.1.mono p.2.1.low
    exact ⟨v,l,t,fun _ => ⟨m,D,f,b,p⟩⟩
  obtain ⟨v,l,t⟩ := (chart H).lim _ (gamma_lt H)
  exact ⟨v,t,l,fun b => (w b).elim⟩

#print axioms ofBounds
#print axioms pos_total
#print axioms neg_total

end OmegaY.PTO.Gap.Thin.HullClosure
