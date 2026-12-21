import OneYTruth.WeakTR.Search

/-! Finite copying data for a lower layer or the terminal layer. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

/-- Last column, layer, bad address and the row before copying. -/
abbrev Plate := ℕ × ℕ × Address × Strip

namespace Plate
def last (u : Plate) := u.1
def level (u : Plate) := u.2.1
def active (u : Plate) := u.2.2.1.1
def cut (u : Plate) := u.2.2.1.2.1
def y (u : Plate) := u.2.2.1.2.2
def data (u : Plate) := u.2.2.2
def span (u : Plate) := last u - y u
def src (u : Plate) (x : ℕ) := y u + 1 + (x - y u - 1) % span u
def block (u : Plate) (x : ℕ) := (x - y u - 1) / span u
def offset (u : Plate) (x : ℕ) := block u x * span u
def foot (u : Plate) := peak (data u) (y u)
def liftBy (u : Plate) (x : ℕ) := block u x * (peak (data u) (last u) - foot u)
def cone (u : Plate) (x : ℕ) : Prop :=
  foot u ≤ peak (data u) (src u x) ∧ root (row (data u) (foot u)).2 (src u x) = y u
instance (u : Plate) (x : ℕ) : Decidable (cone u x) := by unfold cone; infer_instance

def original (u : Plate) (r x : ℕ) := up (row (data u) r).2 x
def levelTop (u : Plate) (x : ℕ) :=
  if level u < active u then
    if x ≤ last u then peak (data u) x
    else if cone u x then peak (data u) (src u x) + liftBy u x
      else peak (data u) (src u x)
  else if x < last u then peak (data u) x
    else if src u x = last u then foot u else peak (data u) (src u x)

def translated (u : Plate) (r x : ℕ) :=
  (original u r (src u x)).map fun p => if p < y u then p else p + offset u x

def leg (u : Plate) (r x : ℕ) :=
  if level u < active u then
    if x ≤ last u then original u r x
    else if cone u x ∧ foot u ≤ r then
      if r < foot u + liftBy u x then
        (original u (foot u) (src u x)).map fun p => p + offset u x
      else (original u (r-liftBy u x) (src u x)).map fun p => p + offset u x
    else translated u r x
  else if x < last u then original u r x
    else if src u x = last u ∧ cut u ≤ r then original u r (y u) else translated u r x

def origin (u : Plate) (x : ℕ) := if x < y u then x else y u + (x-y u)%span u
def apex (u : Plate) (x : ℕ) := tip (data u) (origin u x)

theorem last_pr : Primrec last := Primrec.fst
theorem level_pr : Primrec level := Primrec.fst.comp Primrec.snd
theorem active_pr : Primrec active :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
theorem cut_pr : Primrec cut :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
theorem y_pr : Primrec y :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
theorem data_pr : Primrec data := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
theorem span_pr : Primrec span := Primrec.nat_sub.comp last_pr y_pr

theorem src_pr : Primrec₂ src :=
  Primrec₂.mk (Primrec.nat_add.comp (Primrec.succ.comp (y_pr.comp Primrec.fst))
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp Primrec.snd (y_pr.comp Primrec.fst)) (Primrec.const 1))
      (span_pr.comp Primrec.fst)))

theorem block_pr : Primrec₂ block :=
  Primrec₂.mk (Primrec.nat_div.comp (Primrec.nat_sub.comp
    (Primrec.nat_sub.comp Primrec.snd (y_pr.comp Primrec.fst)) (Primrec.const 1))
    (span_pr.comp Primrec.fst))

theorem offset_pr : Primrec₂ offset := Primrec₂.mk (Primrec.nat_mul.comp
  (block_pr.comp Primrec.fst Primrec.snd) (span_pr.comp Primrec.fst))
theorem foot_pr : Primrec foot := peak_pr.comp data_pr y_pr
theorem lift_pr : Primrec₂ liftBy := Primrec₂.mk (Primrec.nat_mul.comp
  (block_pr.comp Primrec.fst Primrec.snd)
  ((Primrec.nat_sub.comp (peak_pr.comp data_pr last_pr) foot_pr).comp Primrec.fst))
theorem cone_pr {u : α → Plate} {x : α → ℕ} (a : Primrec u) (b : Primrec x) :
    PrimrecPred fun z => cone (u z) (x z) :=
  (Primrec.nat_le.comp (foot_pr.comp a) (peak_pr.comp (data_pr.comp a) (src_pr.comp a b))).and
    (Primrec.eq.comp (root_pr.comp (Primrec.snd.comp ((row_pr.comp data_pr foot_pr).comp a))
      (src_pr.comp a b)) (y_pr.comp a))

theorem top_pr : Primrec₂ levelTop := by
  apply Primrec₂.mk
  have a := @Primrec.fst Plate ℕ _ _
  have b := @Primrec.snd Plate ℕ _ _
  have p := peak_pr.comp (data_pr.comp a) b
  have q := peak_pr.comp (data_pr.comp a) (src_pr.comp a b)
  exact Primrec.ite (Primrec.nat_lt.comp (level_pr.comp a) (active_pr.comp a))
    (Primrec.ite (Primrec.nat_le.comp b (last_pr.comp a)) p
      (Primrec.ite (cone_pr a b) (Primrec.nat_add.comp q (lift_pr.comp a b)) q))
    (Primrec.ite (Primrec.nat_lt.comp b (last_pr.comp a)) p
      (Primrec.ite (Primrec.eq.comp (src_pr.comp a b) (last_pr.comp a)) (foot_pr.comp a) q))

theorem origin_pr : Primrec₂ origin := by
  apply Primrec₂.mk
  have a := @Primrec.fst Plate ℕ _ _
  have b := @Primrec.snd Plate ℕ _ _
  exact Primrec.ite (Primrec.nat_lt.comp b (y_pr.comp a)) b (Primrec.nat_add.comp
    (y_pr.comp a) (Primrec.nat_mod.comp (Primrec.nat_sub.comp b (y_pr.comp a)) (span_pr.comp a)))

theorem apex_pr : Primrec₂ apex := Primrec₂.mk (tip_pr.comp (data_pr.comp Primrec.fst)
  (origin_pr.comp Primrec.fst Primrec.snd))

variable {u : α → Plate} {x r : α → ℕ}
theorem original_pr (a : Primrec u) (b : Primrec r) (c : Primrec x) :
    Primrec fun z => original (u z) (r z) (x z) :=
  up_pr.comp (Primrec.snd.comp (row_pr.comp (data_pr.comp a) b)) c

theorem translated_pr (a : Primrec u) (b : Primrec r) (c : Primrec x) :
    Primrec fun z => translated (u z) (r z) (x z) := by
  unfold translated
  apply Primrec.option_map (original_pr a b (src_pr.comp a c))
  exact Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp Primrec.snd ((y_pr.comp a).comp Primrec.fst))
    Primrec.snd (Primrec.nat_add.comp Primrec.snd ((offset_pr.comp a c).comp Primrec.fst)))

theorem leg_pr (a : Primrec u) (b : Primrec r) (c : Primrec x) :
    Primrec fun z => leg (u z) (r z) (x z) := by
  have m {i : α → ℕ} (t : Primrec i) :
      Primrec (fun z => (original (u z) (i z) (src (u z) (x z))).map
        fun p => p + offset (u z) (x z)) :=
    Primrec.option_map (original_pr a t (src_pr.comp a c)) (Primrec₂.mk
      (Primrec.nat_add.comp Primrec.snd ((offset_pr.comp a c).comp Primrec.fst)))
  have f := foot_pr.comp a
  have l := lift_pr.comp a c
  have d := original_pr a b c
  have tr := translated_pr a b c
  exact Primrec.ite (Primrec.nat_lt.comp (level_pr.comp a) (active_pr.comp a))
    (Primrec.ite (Primrec.nat_le.comp c (last_pr.comp a)) d
      (Primrec.ite ((cone_pr a c).and (Primrec.nat_le.comp f b))
        (Primrec.ite (Primrec.nat_lt.comp b (Primrec.nat_add.comp f l))
          (m f) (m (Primrec.nat_sub.comp b l))) tr))
    (Primrec.ite (Primrec.nat_lt.comp c (last_pr.comp a)) d
      (Primrec.ite ((Primrec.eq.comp (src_pr.comp a c) (last_pr.comp a)).and
        (Primrec.nat_le.comp (cut_pr.comp a) b)) (original_pr a b (y_pr.comp a)) tr))

#print axioms leg_pr
end Plate

end OneY.WeakTR.Chart
