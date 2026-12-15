import OneYTruth.BareGap.Charged

/-! All bands are evaluated on the same coded answer, including moving anchors in cheaper bands. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}


open Enumeration
open OneY.PairPTO.ACA.Geo.Mixed (Ledger Response Inc Cheap Start)
variable {g : Old V}

def slot {B : Type} [LinearOrder B] {n : B} (d : ℕ) (i : Fin r) (x : Ix n) : Form 1 n :=
  fun _ => if i.val < d then some x else none

theorem charge_slot {B : Type} [LinearOrder B] {n : B}
    (d : ℕ) (i : Fin r) (x : Ix n) (f : Tuple n (Axis H)) :
    InternalHull.Price i (value (slot d i x) f) = charge d i (f x) := by
  unfold charge value slot
  split_ifs <;> rfl

namespace Ready
variable (W : Ready H A d r) (C : Arithmetic H A) (e : Num V ≃ Set.Iic W.E)

theorem reflect (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    ∀ ⦃k b c u v⦄, b ≤ c → c < u → Inc C.model (W.L e) (A.S u) v →
      W.atom e k (Digit A v b) (Digit A v c) (Digit A v u) →
        ∃ w, Response C.model d (W.L e) (W.atom e) k b c u v w := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  intro k b c u v bc cu o ctrl
  let a := GOneRead.labels A e v
  let f : Tuple u (Axis H) := fun i => a i.val
  have inc {i j : Num V} (l : i < j) (m : j ≤ u) : a i < a j :=
    o l ((C.nums.lt_succ _ _).mpr m)
  have mono : StrictMono f := fun i j l => inc l j.property.le
  have low : Low f (a u) := fun i => inc i.property le_rfl
  have code : TupleCode.Coded H u f := TupleCode.tuple C.digits W.hi list u v
  obtain ⟨z,h,pin⟩ := W.answer ctrl u f code mono low
  have bd : Low z W.E := fun i => (h.low i).trans_le (e _).property
  obtain ⟨w,l⟩ := TupleCode.encode C.digits C.names.frame C.nums W.hi list _ z h.code bd
  let t := GOneRead.labels A e w
  have eq (i) (d : i < u) : t i = z ⟨i,d⟩ := l ⟨i,d⟩
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro i j ij ju
    change t i < t j
    rw [eq i (ij.trans ju),eq j ju]
    exact h.mono ij
  · intro i iu
    change t i < a c
    rw [eq i iu]
    exact h.low _
  · intro i ic
    apply GOneRead.labels_inj (e := e)
    exact (eq i (ic.trans cu)).trans (pin _ (inc ic cu.le))
  · intro i p x y px xy yu edge
    let Y : Ix u := ⟨y,yu⟩
    let X : Ix u := ⟨x,xy.trans yu⟩
    let P : Ix u := ⟨p,px.trans_lt X.property⟩
    have a₀ : W.rel (InternalHull.Price i (value (slot d i P) f)) (f X) (f Y) := by
      rw [charge_slot]
      exact edge
    have b₀ := h.inner i (slot d i P) X Y a₀
    rw [charge_slot] at b₀
    change W.rel (charge d i (t p)) (t x) (t y)
    rw [eq p P.property,eq x X.property,eq y Y.property]
    exact b₀
  intro i p x px xu cheap edge
  let X : Ix u := ⟨x,xu⟩
  let P : Ix u := ⟨p,px.trans_lt xu⟩
  have ce : Cheap d i (f P) k (a b) := by
    rcases cheap with l|⟨rfl,t,l⟩
    · exact .inl l
    exact .inr ⟨rfl,t,inc l (bc.trans cu.le)⟩
  have endEdge : InternalHull.Price i (value (slot d i P) f) < charge d k (a b) ∧
      W.rel (InternalHull.Price i (value (slot d i P) f)) (f X) (a u) := by
    rw [charge_slot]
    exact ⟨charge_lower ce,edge⟩
  have reply := h.ends i (slot d i P) X endEdge
  rw [charge_slot] at reply
  change W.rel (charge d i (t p)) (t x) (a c)
  rw [eq p P.property,eq x X.property]
  exact reply

noncomputable def ledger (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Ledger C.model d r := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  exact {
    L := W.L e
    R := W.atom e
    ord_def := fun p q => Eval.axis_lt (GOneRead.point W.hi list p) (GOneRead.point W.hi list q)
    edge_def := fun i _ _ _ p q t => W.def_atom e list i p q t
    trans := fun _ _ _ l m => lt_trans l m
    ti := fun _ h => W.induct e list _ (Def.reals h H)
    weaken := fun _ _ _ _ _ l m => W.lower e l m
    chain := fun _ _ _ _ _ h l => W.rows.trans h l
    reply := W.reflect C e list
  }

theorem start (W : Ready H A d (r+1)) (C : Arithmetic H A)
    (e : Num V ≃ Set.Iic W.E) (list : Lists H g.val e) (l : d ≤ r) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Nonempty (Start (W.ledger C e list)) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  obtain ⟨x,hx⟩ := e.surjective ⟨W.p,W.mid.le⟩
  obtain ⟨y,hy⟩ := e.surjective ⟨W.E,show W.E ≤ W.E from le_rfl⟩
  refine ⟨x,y,?_,?_⟩
  · change (e x).val < (e y).val
    rw [hx,hy]
    exact W.mid
  intro i
  change W.rel (charge d i (e x).val) (e x).val (e y).val
  rw [hx,hy]
  by_cases b : i = Fin.last r
  · subst i
    rw [charge,if_neg (show ¬(Fin.last r).val < d from not_lt.mpr l)]
    exact W.init _ l
  have lt : i < Fin.last r := lt_of_le_of_ne (Fin.le_last i) b
  apply W.rows.weaken (W.init (Fin.last r) l) _ (charge_ok _ _ _) (charge_fit fun _ => le_rfl)
  unfold charge
  split <;> exact (Prod.Lex.lt_iff.mpr (.inl lt)).le

end Ready
#print axioms Ready.reflect
#print axioms Ready.start

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
