import OneYTruth.Gap.RowFields

/-!
# Decoding the key part of a numerical table query

For each of the standard positions a single old graph reads the digit
of an arbitrary numerical list. Its output may be a nonstandard number.
The symbol zero denotes the height marker. Every other output uses the
successor graph and the old enumeration to identify its ordinal.
-/
namespace OmegaY.PTO.Gap.Thin.RowMatrix
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull EdgeCode Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}
    {T : Fin r → U} {E : Axis H} {e : Num V ≃ Set.Iic E}
    {g : U}

def Unary (V : ℕ → U → U → Prop) (u : U) (f : Num V → Num V) : Prop :=
  ∀ x y : Num V, Graph.Entry V u x.val y.val ↔ y = f x

theorem unary (H : HeadData V) (f : Num V → Num V) (p : Formula)
    (m : Matrix false p) (fr : ∀ j, p.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j)
    (σ : ℕ → Old V) (w6 : σ 6 = NatPlus.wObj H) (spec : ∀ x y : Num V,
      p.Real (part V) (fun _ => True) (update (update σ 0 (OldInduction.old H x))
        5 (OldInduction.old H y)) (fun _ _ => False) ↔ y = f x) :
    ∃ u : Old V, Unary V u.val f := by
  let w := NatPlus.wObj H
  let q := Formula.and (bel 5 6) p
  let τ := update σ 6 w
  have fr' : ∀ j, q.free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j l
    rcases l with a|a
    · simp only [bel,free] at a
      omega
    exact fr j a
  let Q := fun x y => q.Real (part V) (fun _ => True)
    (update (update τ 0 x) 5 y) (fun _ _ => False)
  have read (x : Num V) (y : Old V) : Q (OldInduction.old H x) y ↔
      y = OldInduction.old H (f x) := by
    simp (disch := decide) only [Q,q,Real,bel,update_self,update_of_ne]
    have a (t : Num V) := spec x t
    have agree (t : Num V) : (update (update τ 0 (OldInduction.old H x)) 5 (OldInduction.old H t)) =
        (update (update σ 0 (OldInduction.old H x)) 5 (OldInduction.old H t)) := by
      have a : τ = σ := by unfold τ w; rw [← w6,update_eq_self]
      rw [a]
    constructor
    · rintro ⟨l,s⟩
      obtain ⟨t,rfl⟩ := NatPlus.numbers H _ (show Mem (part V) y w from l)
      rw [agree] at s
      exact congrArg _ ((a t).mp s)
    rintro rfl
    refine ⟨?_,?_⟩
    · exact NatPlus.mem H _
    · rw [agree]
      exact (a _).mpr rfl
  have funrel (x : Old V) (b : Mem (part V) x w) : ∃ y, ∀ z, Q x z ↔ z = y := by
    obtain ⟨x,rfl⟩ := NatPlus.numbers H _ b
    exact ⟨_,read x⟩
  obtain ⟨u,_,v⟩ := Image.graph H.model q (.both (.mem _ _) m) fr' τ w Q
    (fun _ _ => Iff.rfl) funrel
  refine ⟨u,fun x y => (Image.entry_part H _ (OldInduction.old H x)
    (OldInduction.old H y)).symm.trans ?_⟩
  rw [v,and_iff_right (NatPlus.mem H x),read,(OldInduction.old_inj H).eq_iff]

theorem digit_graph (P : PairGraph.Defines H (TupleCode.Digit A)) (i : Num V) :
    ∃ u : Old V, Unary V u.val (fun q => TupleCode.Digit A q i) := by
  let σ := update (fun _ : ℕ => NatPlus.wObj H) 7 (OldInduction.old H i)
  refine unary H _ (P.form 6 0 7 5) (P.small _ _ _ _) ?_ σ (by simp [σ]) ?_
  · intro j l
    have := P.slots _ _ _ _ j l
    omega
  intro x y
  apply Iff.trans _ eq_comm
  exact P.spec _ _ _ _ _ x i y (by simp [σ,NatPlus.wObj]) (by simp [OldInduction.old])
    (by simp [σ,OldInduction.old]) (by simp [OldInduction.old])

theorem succ_graph (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A) :
    ∃ u : Old V, Unary V u.val A.S := by
  letI := numOrder H
  refine unary H _ (Check.succOf 0 5) (Pure.succ_matrix _ _) ?_
    (fun _ => NatPlus.wObj H) rfl ?_
  · intro j l
    have := Pure.succ_slots _ _ j l
    omega
  intro x y
  rw [Check.succ_real]
  simp (disch := decide) only [update_self,update_of_ne]
  exact OldInduction.osucc H F A h.succ x y

def Decode (V : ℕ → U → U → Prop) (w a g s z f q t : U) : Prop :=
  ∃ d, Mem V d w ∧ Graph.Entry V f q d ∧
    ((d = z ∧ t = a) ∨ ∃ i, Mem V i w ∧ Graph.Entry V s i d ∧ Mem V t a ∧ Graph.Entry V g i t)

theorem decode_small (m : Fin k) :
    Small V (fun σ => Decode V (σ 1) (σ 16) (σ 17) (σ 18) (σ (sl 0)) (σ (sl m.val + 3))
      (σ 11) (σ (var m))) := by
  have a := Small.entry (V := V) (i := 18) (j := 26) (k := 25)
    (.inr (by decide)) (.inr (by decide)) (.inr (by decide))
  have b := Small.mem (V := V) (i := var m) (j := 16) (by unfold var sl; omega) (by decide)
  have c := Small.entry (V := V) (i := 17) (j := 26) (k := var m)
    (.inr (by decide)) (.inr (by decide)) (.inr (by unfold var sl; omega))
  have d := Small.ex (i := 26) (j := 1) (by decide) (by decide) (by decide) (a.and (b.and c))
  have e := (Small.eq (V := V) (i := 25) (j := sl 0) (by decide) (by decide)).and
    (Small.eq (i := var m) (j := 16) (by unfold var sl; omega) (by decide))
  have f := Small.entry (V := V) (i := sl m.val + 3) (j := 11) (k := 25)
    (.inr (by unfold sl; omega)) (.inr (by decide)) (.inr (by decide))
  apply (Small.ex (i := 25) (j := 1) (by decide) (by decide) (by decide)
    (f.and (e.or d))).congr
  simp (disch := omega) only [Decode,var,sl,update_self,update_of_ne,implies_true]

variable [LinearOrder (Num V)] (h : KeyDecode.Numbers A)

theorem coord_valid (e : Num V ≃ Set.Iic E) (hi : E < a H) (i : Num V) :
    ValidDigit H (h.coord e i) := by
  rcases h.pred i with rfl|⟨j,rfl⟩
  · rw [h.coord_zero]
    exact fun _ b => (WithTop.coe_ne_top b.symm).elim
  rw [h.coord_succ]
  intro z eq
  obtain rfl := WithTop.coe_injective eq
  exact (e j).property.trans_lt hi

theorem decode_iff {s f : U} (hi : E < a H) (list : Lists H g e)
    (succ : Unary V s A.S) (i : Num V) (digit : Unary V f (fun q => TupleCode.Digit A q i))
    (q : Num V) (t : U) :
    Decode V H.omega H.height g s A.zero.val f q.val t ↔
      t = mark H (h.coord e (TupleCode.Digit A q i)) := by
  let v := TupleCode.Digit A q i
  have entry (d : U) (m : Mem V d H.omega) :
      Graph.Entry V f q.val d ↔ d = v.val :=
    (digit q ⟨d,(H.numbers _).mpr m⟩).trans Subtype.val_inj.symm
  constructor
  · rintro ⟨d,m,b,o⟩
    obtain rfl := (entry d m).mp b
    rcases o with ⟨z,a⟩|⟨u,l,c,b,edge⟩
    · have z' : v = A.zero := Subtype.ext z
      rw [show TupleCode.Digit A q i = A.zero from z',h.coord_zero]
      exact a
    let x : Num V := ⟨u,(H.numbers _).mpr l⟩
    have eq : v = A.S x := (succ x v).mp c
    obtain ⟨y,ly,rfl⟩ := ((chart H).old _).mp b
    rw [show TupleCode.Digit A q i = A.S x from eq,h.coord_succ,(list x y ly).mp edge]
    rfl
  rintro rfl
  refine ⟨v.val,(H.numbers _).mp v.property,(digit q v).mpr rfl,?_⟩
  rcases h.pred v with eq|⟨j,eq⟩
  · rw [show TupleCode.Digit A q i = A.zero from eq,h.coord_zero]
    exact .inl ⟨congrArg Subtype.val eq,rfl⟩
  have l := (e j).property.trans_lt hi
  rw [show TupleCode.Digit A q i = A.S j from eq.symm,h.coord_succ]
  exact .inr ⟨j.val,(H.numbers _).mp j.property,(succ j v).mpr eq.symm,l,(list j _ l).mpr rfl⟩

#print axioms digit_graph
#print axioms succ_graph
#print axioms decode_iff
end OmegaY.PTO.Gap.Thin.RowMatrix
