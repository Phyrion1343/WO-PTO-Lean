import OneYTruth.Gap.PairSum

/-! §8.2–8.3. A clock on old ordinals of an arbitrary head.
The sum is computed in the head, not by measuring an external order type. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open OneY.PairPTO.ACA.Second Reduct PairLex
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)

abbrev O := Set.Iio (a H)

def obj (x : O H) : Old V :=
  ⟨x.val.val,((H.ordinals _).mp ((old_iff H _).mp x.property)).1⟩

def asOrd (x : Old V) (o : Head.Ord (part V) x) : O H :=
  let m := (H.height_iff _).mpr o
  ⟨(⟨x.val,.inl m⟩ : {z : U // Mem V z H.height ∨ z = H.height}),m⟩

theorem ord (x : O H) : Head.Ord (part V) (obj H x) := (H.height_iff _).mp x.property

theorem obj_inj : Function.Injective (obj H) :=
  fun _ _ e => Subtype.ext (Axis.injective (congrArg (fun u : Old V => u.val) e))

theorem lt_iff (x y : O H) : x < y ↔ Mem (part V) (obj H x) (obj H y) := Iff.rfl

noncomputable def zero : O H :=
  asOrd H H.omega_head.1.1.choose
    (member_ord ((H.height_iff ⟨H.omega,H.shared⟩).mp (omega_below H))
      H.omega_head.1.1.choose_spec.1)

theorem empty (t : Old V) : ¬ Mem (part V) t (obj H (zero H)) :=
  H.omega_head.1.1.choose_spec.2 t

noncomputable def next (x : O H) : O H :=
  asOrd H (successor H (obj H x)).choose
    (ord_succ (ord H x) (successor H (obj H x)).choose_spec)

theorem succ (x : O H) (t : Old V) :
    Mem (part V) t (obj H (next H x)) ↔ Mem (part V) t (obj H x) ∨ t = obj H x :=
  (successor H (obj H x)).choose_spec t

theorem lt_next (x : O H) : x < next H x := (succ H x _).mpr (.inr rfl)

theorem lt_next_iff (x y : O H) : x < next H y ↔ x ≤ y := by
  rw [lt_iff,succ,← lt_iff,(obj_inj H).eq_iff,le_iff_lt_or_eq]

def cast (n : Num V) : O H :=
  ⟨number H n,(number_lt H n).trans (gamma_lt H)⟩

theorem cast_strict : letI := numOrder H; StrictMono (cast H) := fun _ _ l => l

def omega : O H := ⟨γ H,gamma_lt H⟩

theorem num_lt_omega (n : Num V) : cast H n < omega H := number_lt H n

theorem zero_lt_omega : zero H < omega H := H.omega_head.1.1.choose_spec.1

def Sum (x y : O H) (w : Old V) : Prop :=
  SumDomain (part V) (obj H (zero H)) (obj H (next H (zero H))) (obj H x) (obj H y) w

theorem domain (x y : O H) : ∃ w, Sum H x y w :=
  sumDomain H.model (ord H _) (ord H _) (lt_next H _) (ord H _) (ord H _)

noncomputable def sumSet (x y : O H) := (domain H x y).choose

theorem spec (x y : O H) : Sum H x y (sumSet H x y) := (domain H x y).choose_spec

theorem measure (x y : O H) : ∃ z : O H, Size (part V) (sumSet H x y) (obj H z) := by
  have p := SumDomain.pairs (spec H x y)
  obtain ⟨z,h⟩ := size H.model p
  exact ⟨asOrd H z (h.ord H.model p),h⟩

noncomputable def add (x y : O H) := (measure H x y).choose

theorem add_spec (x y : O H) : Size (part V) (sumSet H x y) (obj H (add H x y)) :=
  (measure H x y).choose_spec

theorem grows (x y : O H) : x ≤ add H x y :=
  le_of_not_gt ((lt_iff H _ _).not.mpr (SumDomain.grows H.model (spec H x y) (add_spec H x y)))

theorem strict (x : O H) : StrictMono (add H x) := by
  intro y z l
  obtain ⟨i,t⟩ := SumDomain.segment H.model (spec H x y) (spec H x z) l
  rw [lt_iff]
  exact t.less H.model (SumDomain.pairs (spec H x z)) (add_spec H x y) (add_spec H x z)

noncomputable def accum : Uniform.Accum (O H) where
  start := zero H
  add := add H
  grows := grows H
  strict := strict H

variable {X : Type} [LinearOrder X] {k : ℕ}

noncomputable def tick (rank : O H → X) :=
  (accum H).stage (k:=k) (cast H) rank

theorem tick_legal {rank : O H → X} (h : StrictMono rank) (x : Uniform.Address (Num V) (O H) k) :
    Monotone (ofLex (tick H rank x)) := (accum H).stage_legal h _ x

theorem tick_strict {rank : O H → X} (h : StrictMono rank) :
    letI := numOrder H
    StrictMono (tick H (k:=k) rank) := by
  letI := numOrder H
  exact (accum H).stage_order (cast_strict H) h

#print axioms grows
#print axioms strict
#print axioms tick_strict
end OmegaY.PTO.Gap.Thin.HeadClock
