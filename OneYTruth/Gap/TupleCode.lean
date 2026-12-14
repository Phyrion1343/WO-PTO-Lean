import OneYTruth.Gap.TupleLookup

/-!
# Finite tuples on a closed old interval

The tuple sort is the collection of functions represented by actual
graphs in the head, with domain an internal natural number. A numerical
list code produces such a graph by replacement. Conversely each graph
with labels in the enumerated interval admits a numerical list code:
separate the set of attainable prefix lengths and use internal induction
and the single-symbol append law. The endpoints and the lengths may be
nonstandard.
-/
namespace OmegaY.PTO.Gap.Thin.TupleCode
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical

variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
    {g : Old V} {E : Axis H} {e : Num V ≃ Set.Iic E}
    {k r : ℕ}

def Coded (H : HeadData V) [LinearOrder (Num V)] (n : Num V) (f : Tuple n (Axis H)) :=
  ∃ t : Old V, Graph.OnDomain V t.val n.val ∧
    ∀ i : Ix n, Graph.Entry V t.val i.val.val (f i).val

def language (H : HeadData V) [LinearOrder (Num V)]
    (d : ∀ n : Num V, InternalHull.Diagram k r n → Prop) :
    InternalHull.Syntax (Num V) (Axis H) k r :=
  ⟨Coded H,d⟩

theorem below [LinearOrder (Num V)] {n : Num V} {f : Tuple n (Axis H)} (c : Coded H n f) :
    Low f (a H) := by
  obtain ⟨t,_,j⟩ := c
  intro i
  exact ((H.ordinals _).mpr ⟨(Image.old_coords H t (j i)).2,(f i).ord⟩)

def att (z : Axis H) (hz : z < a H) : Old V :=
  ⟨z.val,((H.ordinals _).mp hz).1⟩

theorem at_ord (z : Axis H) (hz : z < a H) :
    Head.Ord (part V) (att z hz) := (H.height_iff _).mp hz

theorem labels (hi : E < a H) (list : Lists H g.val e) (i : Num V) (t : Old V) :
    Head.Ord (part V) t ∧ Graph.Entry (part V) g (OldInduction.old H i) t ↔
      t = att (e i).val ((e i).property.trans_lt hi) := by
  rw [← H.height_iff,Image.entry_part H]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨u,b,eq⟩ := ((chart H).old _).mp l
    change u.val = t.val at eq
    have n := (list i u b).mp (eq.symm ▸ h)
    apply Subtype.ext
    exact eq.symm.trans (congrArg Axis.val n.symm)
  · rintro rfl
    exact ⟨(e i).property.trans_lt hi,(list _ _ ((e i).property.trans_lt hi)).mpr rfl⟩

abbrev Digit (A : Raw (Tests V)) (i j : Num V) := A.lookup (A.pair i j)

variable (P : PairGraph.Defines H (Digit A))

def test (w u v i y : ℕ) :=
  let j := w+u+v+i+y+1
  bounded j w (.and (P.form w v i j) (.and (Index.ordinal y) (Graph.entry u j y)))

theorem test_matrix (w u v i y : ℕ) : Matrix false (test P w u v i y) :=
  .bd _ _ (by omega) (.both (P.small _ _ _ _)
    (.both (Index.Pure.ordinal_matrix _) (Pure.entry_matrix _ _ _)))

theorem ord_slots (x j : ℕ) (h : (Index.ordinal x).free false j) : j = x := by
  simp only [Index.ordinal,Index.transitive,Formula.all,Formula.imp,free,bel,forall_const] at h
  omega

theorem test_slots (w u v i y j : ℕ) (h : (test P w u v i y).free false j) :
    j = w ∨ j = u ∨ j = v ∨ j = i ∨ j = y := by
  have a := P.slots w v i (w+u+v+i+y+1) j
  have b := ord_slots y j
  have c := Pure.entry_slots u (w+u+v+i+y+1) y j
  simp only [test,bounded,bel,free,forall_const] at h
  grind only

theorem test_real (hi : E < a H) (list : Lists H g.val e)
    (w u v i y : ℕ) (σ : ℕ → Old V) (a b : Num V)
    (hw : (σ w).val = H.omega) (hu : σ u = g) (hv : (σ v).val = a.val)
    (hi' : (σ i).val = b.val) :
    (test P w u v i y).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      σ y = att (e (Digit A a b)).val ((e _).property.trans_lt hi) := by
  let j := w+u+v+i+y+1
  have eq : (∃ c : Num V, Digit A a b = c ∧
      Head.Ord (part V) (σ y) ∧ Graph.Entry (part V) g (OldInduction.old H c) (σ y)) ↔
      σ y = att (e (Digit A a b)).val ((e _).property.trans_lt hi) := by
    simp only [exists_eq_left']
    exact labels hi list _ _
  apply Iff.trans _ eq
  rw [test,PairGraph.bounded_num H _ _ _ (by omega) σ hw]
  refine exists_congr fun c => ?_
  rw [Real,Real,Index.ordinal_real,Graph.entry_real]
  refine and_congr (P.spec _ _ _ _ _ a b c ?_ ?_ ?_ ?_) ?_ <;>
    simp (disch := omega) only [update_self,update_of_ne,hu,hw,hv,hi',PairGraph.oldNum,
      OldInduction.old]

include P in
theorem tuple (hi : E < a H) (list : Lists H g.val e) (n v : Num V) :
    letI := numOrder H
    Coded H n (fun i => (e (Digit A v i.val)).val) := by
  letI := numOrder H
  let σ : ℕ → Old V :=
    update (update (fun _ => NatPlus.wObj H) 7 g) 8 (OldInduction.old H v)
  let p := test P 6 7 8 0 5
  let T := fun (x y : Old V) => p.Real (part V) (fun _ => True)
    (update (update σ 0 x) 5 y) (fun _ _ => False)
  have spec (i : Num V) (y : Old V) : T (OldInduction.old H i) y ↔
      y = att (e (Digit A v i)).val ((e _).property.trans_lt hi) := by
    have l := test_real P hi list 6 7 8 0 5
      (update (update σ 0 (OldInduction.old H i)) 5 y) v i
    simpa only [T,p,update_self] using l (by simp [σ,NatPlus.wObj]) (by simp [σ])
      (by simp [σ,OldInduction.old]) (by simp [OldInduction.old])
  have slot : ∀ j, p.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j l
    have t := test_slots P 6 7 8 0 5 j l
    omega
  have func (x : Old V) (b : Mem (part V) x (OldInduction.old H n)) :
      ∃ y, ∀ z, T x z ↔ z = y := by
    let i : Num V := ⟨x.val,OldInduction.down H n x b⟩
    exact ⟨_,spec i⟩
  obtain ⟨t,m,h⟩ := Image.graph H.model p (test_matrix _ _ _ _ _ _) slot σ
    (OldInduction.old H n) T (fun _ _ => Iff.rfl) func
  refine ⟨t,(Image.onDomain_part H _ _).mp m,fun i => ?_⟩
  let y := att (e (Digit A v i.val)).val ((e _).property.trans_lt hi)
  exact (Image.entry_part H t (OldInduction.old H i.val) y).mp
    ((h _ _).mpr ⟨i.property,(spec i.val y).mpr rfl⟩)

/-- Slot 0 is the length under consideration, 1 is the number object.
Slot 6 is the maximum length, 7 the enumeration and 8 the tuple graph. -/
def initial := bounded 3 1 (.all 4 (.imp (bel 4 0) (.imp (bel 4 6)
  (.ex 5 (.and (test P 1 7 3 4 5) (Graph.entry 8 4 5))))))

theorem initial_matrix : Matrix false (initial P) :=
  .bd _ _ (by decide) (Val.all_matrix _ (Val.imp_matrix (.mem _ _)
    (Val.imp_matrix (.mem _ _) (.exists' _ rfl (.both (test_matrix _ _ _ _ _ _)
      (Pure.entry_matrix _ _ _))))))

theorem initial_fresh : ¬(initial P).free false 2 := by
  have l := test_slots P 1 7 3 4 5 2
  have t := Pure.entry_slots 8 4 5 2
  simp only [initial,bounded,Formula.all,Formula.imp,bel,free,forall_const]
  grind only

def initialEnv (H : HeadData V) (n : Num V) (g t : Old V) :=
  update (update (update (fun _ : ℕ => NatPlus.wObj H) 6 (OldInduction.old H n)) 7 g) 8 t

def Prefix (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E) (t : Old V) (n m : Num V) :=
  ∃ v, ∀ i : Num V, Mem V i.val m.val → Mem V i.val n.val →
    Graph.Entry V t.val i.val (e (Digit A v i)).val.val

theorem initial_real (hi : E < a H) (list : Lists H g.val e)
    (n : Num V) (t : Old V) (m : Num V) :
    (initial P).Real (part V) (fun _ => True)
      (update (initialEnv H n g t) 0 (OldInduction.old H m)) (fun _ _ => False) ↔
      Prefix A e t n m := by
  rw [initial,PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [initialEnv,NatPlus.wObj])]
  refine exists_congr fun v => ?_
  simp (disch := decide) only [real_all,real_imp,Real,bel,Graph.entry_real,
    initialEnv,update_self,update_of_ne]
  have eq (i : Num V) (y : Old V) := test_real P hi list 1 7 3 4 5
    (update (update (update (update (initialEnv H n g t) 0 (OldInduction.old H m))
      3 (PairGraph.oldNum H v)) 4 (OldInduction.old H i)) 5 y) v i
    (by simp [initialEnv,NatPlus.wObj]) (by simp [initialEnv])
    (by simp [PairGraph.oldNum]) (by simp [OldInduction.old])
  simp (disch := decide) only [initialEnv,update_self] at eq
  constructor
  · intro q i l a
    obtain ⟨y,r,s⟩ := q (OldInduction.old H i) l a
    obtain rfl := (eq i y).mp r
    exact (Image.entry_part H t (OldInduction.old H i) _).mp s
  · intro q x l a
    let i : Num V := ⟨x.val,OldInduction.down H m x l⟩
    let y := att (e (Digit A v i)).val ((e _).property.trans_lt hi)
    exact ⟨y,(eq i y).mpr rfl,(Image.entry_part H t x y).mpr (q i l a)⟩

include P in
theorem encode (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (hi : E < a H) (list : Lists H g.val e) (n : Num V) :
    letI := numOrder H
    ∀ f : Tuple n (Axis H), Coded H n f → Low f E →
      ∃ v, ∀ i : Ix n, (e (Digit A v i.val)).val = f i := by
  letI := numOrder H
  rintro f ⟨t,dom,d⟩ low
  obtain ⟨b,hb⟩ := H.model.separate _ (initial_matrix P) (initial_fresh P)
    (initialEnv H n g t) (fun _ _ => False)
  have cut (m : Num V) : Mem V m.val b.val ↔ Prefix A e t n m :=
    (hb (OldInduction.old H m)).trans ((and_iff_right (show Mem (part V)
      (OldInduction.old H m) (initialEnv H n g t 1) from NatPlus.mem H m)).trans
      (initial_real P hi list n t m))
  have adm : RealObj V b.val := by
    intro x l
    let u : Old V := ⟨x,H.closed b.property l⟩
    exact (H.numbers _).mpr ((hb u).mp l).1
  have ok : Reals V (Prefix A e t n) :=
    ⟨b.val,adm,funext fun m => propext (cut m)⟩
  have all : ∀ m, Prefix A e t n m := by
    apply F.induction _ ok
    intro m ih
    rcases h.pred m with rfl|⟨j,rfl⟩
    · exact ⟨A.zero,fun i l => (h.zero _ ((F.order _ _).mp l)).elim⟩
    obtain ⟨v,hv⟩ := ih j ((h.agree _ _).mpr (h.step j))
    by_cases lt : j < n
    · let i : Ix n := ⟨j,lt⟩
      obtain ⟨x,hx⟩ := e.surjective ⟨f i,(low i).le⟩
      obtain ⟨u,hu,w⟩ := A.append v j x
      refine ⟨u,fun l m b => ?_⟩
      rcases ((h.lt_succ j l).mp m).lt_or_eq with p|rfl
      · rw [Digit,w _ ((h.agree _ _).mpr p)]
        exact hv _ p b
      · rw [Digit,hu,hx]
        exact d i
    exact ⟨v,fun i _ b => hv i ((show i < n from b).trans_le (le_of_not_gt lt)) b⟩
  obtain ⟨v,hv⟩ := all n
  exact ⟨v,fun i => Axis.injective (dom.single (hv i.val i.property i.property) (d i))⟩

theorem arrays (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hi : E < a H) (list : Lists H g.val e)
    (d : letI := numOrder H; ∀ n : Num V, InternalHull.Diagram k (r+1) n → Prop)
    (R : InternalHull.Rel k (r+1) (Axis H))
    (query : letI := numOrder H; EdgeCode.Bounded H (Rows.demand h R e))
    (sep : letI := numOrder H
           ∀ n (f : Tuple n (Axis H)), Coded H n f → StrictMono f →
             ∀ b, b ≤ E → Low f b → ∀ p : Profile k (r+1) (Axis H), d n (table R b p f)) :
    letI := numOrder H
    Rows.Arrays h (language H d) R e := by
  letI := numOrder H
  let P := TupleLookup.definitionOf H A F h.zero h.succ law mix
  exact ⟨query,tuple P hi list,encode P F h hi list,sep⟩

#print axioms tuple
#print axioms encode
#print axioms arrays

end OmegaY.PTO.Gap.Thin.TupleCode
