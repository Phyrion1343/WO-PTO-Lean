import OneYTruth.Gap.Recode

/-!
# Program projections as actual old graphs

Use the arithmetic pairing law to define pairing from addition and
multiplication. The formulas only quantify over members of the shared
number object apart from quantifiers internal to the two operations.
Replacement in the head gives both inverse graphs.
-/
namespace OmegaY.PTO.Gap.Thin.PairGraph
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop}

structure Defines (H : HeadData V) (f : Num V → Num V → Num V) where
  form : ℕ → ℕ → ℕ → ℕ → Formula
  small : ∀ w x y z, Matrix false (form w x y z)
  slots : ∀ w x y z j, (form w x y z).free false j → j = w ∨ j = x ∨ j = y ∨ j = z
  spec : ∀ w x y z (σ : ℕ → Old V) (i j k : Num V),
    (σ w).val = H.omega → (σ x).val = i.val → (σ y).val = j.val → (σ z).val = k.val →
    ((form w x y z).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔ f i j = k)

variable (H : HeadData V)

def oldNum (i : Num V) : Old V := ⟨i.val,H.num_old i⟩

theorem bounded_num (p : Formula) (b w : ℕ) (n : b ≠ w)
    (σ : ℕ → Old V) (hw : (σ w).val = H.omega) :
    (bounded b w p).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      ∃ i : Num V, p.Real (part V) (fun _ => True) (update σ b (oldNum H i)) (fun _ _ => False) := by
  simp only [bounded,bel,Real,update_self,update_of_ne n.symm]
  constructor
  · rintro ⟨u,m,h⟩
    change Mem V u.val (σ w).val at m
    rw [hw] at m
    exact ⟨⟨u.val,(H.numbers _).mpr m⟩,h⟩
  · rintro ⟨i,h⟩
    refine ⟨oldNum H i,?_,h⟩
    change Mem V i.val (σ w).val
    rw [hw]
    exact (H.numbers _).mp i.property

variable {H} {f g : Num V → Num V → Num V} (P : Defines H f) (T : Defines H g)

def pairing (w x y z : ℕ) : Formula :=
  let m := w+x+y+z+1
  let n := m+1
  bounded m w (alt
    (.and (bel x y) (.and (T.form w y y m) (P.form w m x z)))
    (.and (.neg (bel x y)) (.and (T.form w x x m)
      (bounded n w (.and (P.form w m x n) (P.form w n y z))))))

theorem pairing_small (w x y z : ℕ) : Matrix false (pairing P T w x y z) :=
  .bd _ _ (by omega) (Val.alt_matrix
    (.both (.mem _ _) (.both (T.small _ _ _ _) (P.small _ _ _ _)))
    (.both (.neg (.mem _ _)) (.both (T.small _ _ _ _)
      (.bd _ _ (by omega) (.both (P.small _ _ _ _) (P.small _ _ _ _))))))

theorem pairing_slots (w x y z j : ℕ) (h : (pairing P T w x y z).free false j) :
    j = w ∨ j = x ∨ j = y ∨ j = z := by
  let m := w+x+y+z+1
  have a := T.slots w y y m j
  have b := P.slots w m x z j
  have c := T.slots w x x m j
  have d := P.slots w m x (m+1) j
  have e := P.slots w (m+1) y z j
  simp only [pairing,bounded,alt,bel,free,forall_const] at h
  unfold m at *
  grind only

variable (H) (A : Frame V (fun _ => True)) (R : Raw (Tests V))
    (law : PA.PairLaw R (PA.numbers R))
    (plus : Defines H (PA.numbers R).plus) (times : Defines H (PA.numbers R).times)

include A law in
theorem pairing_real (w x y z : ℕ) (σ : ℕ → Old V) (i j k : Num V)
    (hw : (σ w).val = H.omega) (hx : (σ x).val = i.val)
    (hy : (σ y).val = j.val) (hz : (σ z).val = k.val) :
    (pairing plus times w x y z).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      R.pair i j = k := by
  let m := w+x+y+z+1
  let n := m+1
  let B := PA.numbers R
  unfold pairing
  dsimp only
  rw [bounded_num H _ _ _ (by omega) σ hw]
  have eq : (∃ t : Num V,
      (Tests V lessIndex i j ∧ B.times j j = t ∧ B.plus t i = k) ∨
      (¬Tests V lessIndex i j ∧ B.times i i = t ∧ ∃ u, B.plus t i = u ∧ B.plus u j = k)) ↔
      R.pair i j = k := by
    by_cases a : Tests V lessIndex i j
    · simp only [a,not_true_eq_false,false_and,or_false,true_and,exists_eq_left']
      exact congrArg (fun u => u = k) ((law i j).1 a) |>.to_iff
    · simp only [a,not_false_eq_true,false_and,false_or,true_and,exists_eq_left']
      exact congrArg (fun u => u = k) ((law i j).2 a) |>.to_iff
  apply Iff.trans _ eq
  refine exists_congr fun t => ?_
  let τ := update σ m (oldNum H t)
  have aw : (τ w).val = H.omega := by
    simpa only [τ,update_of_ne (show w ≠ m by unfold m; omega)] using hw
  have ax : (τ x).val = i.val := by
    simpa only [τ,update_of_ne (show x ≠ m by unfold m; omega)] using hx
  have ay : (τ y).val = j.val := by
    simpa only [τ,update_of_ne (show y ≠ m by unfold m; omega)] using hy
  have az : (τ z).val = k.val := by
    simpa only [τ,update_of_ne (show z ≠ m by unfold m; omega)] using hz
  have at' : (τ m).val = t.val := by simp [τ,oldNum]
  have lt : (bel x y).Real (part V) (fun _ => True) τ (fun _ _ => False) ↔
      Tests V lessIndex i j := by
    change Mem V (τ x).val (τ y).val ↔ _
    rw [ax,ay,A.order]
  rw [real_alt, Real, Real, Real, Real, Real, lt, times.spec w y y m τ j j t aw ay ay at',
    plus.spec _ _ _ _ τ t i k aw at' ax az,
    times.spec _ _ _ _ τ i i t aw ax ax at',
    bounded_num H _ _ _ (by omega) τ aw]
  refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun u => ?_)))
  rw [Real]
  refine and_congr (plus.spec w m x n _ t i u ?_ ?_ ?_ ?_)
    (plus.spec w n y z _ u j k ?_ ?_ ?_ ?_) <;>
    first
    | (rw [update_of_ne (by omega)]; assumption)
    | (unfold n m; rw [update_self]; rfl)


noncomputable def binary (A : Frame V (fun _ => True)) (R : Raw (Tests V)) (law : PA.PairLaw R (PA.numbers R))
    (plus : Defines H (PA.numbers R).plus) (times : Defines H (PA.numbers R).times) : Defines H R.pair where
  form := pairing plus times
  small := pairing_small plus times
  slots := pairing_slots plus times
  spec := pairing_real H A R law plus times

def projection (B : Defines H R.pair) (side : Bool) :=
  bounded 7 6 (bounded 8 6 (.and (B.form 6 7 8 0) (.eq 5 (if side then 7 else 8))))

theorem projection_small (B : Defines H R.pair) (side : Bool) :
    Matrix false (projection H R B side) :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.both (B.small _ _ _ _) (.eq _ _)))

theorem projection_slots (B : Defines H R.pair) (side : Bool) (j : ℕ)
    (h : (projection H R B side).free false j) : j = 0 ∨ j = 5 ∨ 6 ≤ j := by
  have t := B.slots 6 7 8 0 j
  cases side <;> simp [projection,bounded,bel,free] at h <;> grind only

def get (side : Bool) : Num V → Num V := if side then R.left else R.right

theorem projection_real (B : Defines H R.pair) (side : Bool)
    (i : Num V) (y : Old V) :
    (projection H R B side).Real (part V) (fun _ => True)
      (update (update (fun _ => ⟨H.omega,H.shared⟩) 0 (oldNum H i)) 5 y)
        (fun _ _ => False) ↔ y = oldNum H (get R side i) := by
  let σ := update (update (fun _ : ℕ => (⟨H.omega,H.shared⟩ : Old V)) 0 (oldNum H i)) 5 y
  have hw : (σ 6).val = H.omega := by simp [σ]
  rw [projection,bounded_num H _ _ _ (by decide) σ hw]
  have eq : (∃ a b : Num V, R.pair a b = i ∧ y = oldNum H (if side then a else b)) ↔
      y = oldNum H (get R side i) := by
    constructor
    · rintro ⟨a,b,rfl,rfl⟩
      cases side <;> simp [get,R.left_pair,R.right_pair]
    · intro m
      refine ⟨R.left i,R.right i,R.pair_unpair i,?_⟩
      cases side <;> exact m
  apply Iff.trans _ eq
  refine exists_congr fun a => ?_
  rw [bounded_num H _ _ _ (by decide) _ (by simp [σ])]
  refine exists_congr fun b => ?_
  rw [Real]
  refine and_congr (B.spec 6 7 8 0 _ a b i ?_ ?_ ?_ ?_) ?_ <;>
    cases side <;> simp [Real,σ,oldNum]

theorem projection_graph (B : Defines H R.pair) (side : Bool) :
    ∃ f : Old V, Graph.OnDomain V f.val H.omega ∧
      ∀ i j : Num V, Graph.Entry V f.val i.val j.val ↔ j = get R side i := by
  let w : Old V := ⟨H.omega,H.shared⟩
  let σ : ℕ → Old V := fun _ => w
  let p := projection H R B side
  let relation := fun x y => p.Real (part V) (fun _ => True)
    (update (update σ 0 x) 5 y) (fun _ _ => False)
  have funrel : ∀ x, Mem (part V) x w → ∃ y, ∀ z, relation x z ↔ z = y := by
    intro x hx
    let i : Num V := ⟨x.val,(H.numbers _).mpr hx⟩
    exact ⟨oldNum H (get R side i),projection_real H R B side i⟩
  obtain ⟨f,d,h⟩ := Image.graph H.model p (projection_small H R B side)
    (projection_slots H R B side) σ w relation (fun _ _ => Iff.rfl) funrel
  refine ⟨f,(Image.onDomain_part H f w).mp d,fun i j => ?_⟩
  have mem : Mem (part V) (oldNum H i) w := (H.numbers _).mp i.property
  refine (Image.entry_part H f (oldNum H i) (oldNum H j)).symm.trans ?_
  rw [h,and_iff_right mem]
  exact (projection_real H R B side i _).trans
    ⟨fun m => Subtype.ext (congrArg (fun x : Old V => x.val) m),congrArg (oldNum H)⟩

include A law plus times in
theorem projections : Nonempty (Enumeration.Projections V) := by
  let B := binary H A R law plus times
  obtain ⟨l,_,hl⟩ := projection_graph H R B true
  obtain ⟨r,_,hr⟩ := projection_graph H R B false
  exact ⟨⟨l.val,r.val,fun i j => (hl i j).trans (R.fst_graph i j).symm,
    fun i j => (hr i j).trans (R.snd_graph i j).symm⟩⟩

#print axioms pairing_real
#print axioms projection_graph
#print axioms projections

end OmegaY.PTO.Gap.Thin.PairGraph
