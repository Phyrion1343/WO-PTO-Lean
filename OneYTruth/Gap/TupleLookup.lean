import OneYTruth.Gap.Mixed

/-!
# Internal lookup on arbitrary lengths

The numerical program first iterates the right projection and then
takes the left projection. Its value is certified by an actual graph in
the head, using the mixed induction instances already needed for pairing.
-/
namespace OmegaY.PTO.Gap.Thin.TupleLookup
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct NatPlus PairGraph
open Nat.Partrec (Code)

def skip : Code := .prec .id (.comp .right (.comp .right .right))

theorem primitive : NoSearch skip := by
  simp only [skip,Code.id,NoSearch,true_and]

variable {N : Type} {W : ℕ → N → N → Prop} (B : Raw W)

noncomputable def rest (x i : N) : N := (B.total skip primitive (B.pair x i)).choose

theorem rest_spec (x i : N) : B.run skip (B.pair x i) (rest B x i) :=
  (B.total skip primitive (B.pair x i)).choose_spec

theorem rest_zero (x : N) : rest B x B.zero = x := by
  apply B.functional _ _ _ _ (rest_spec _ _ _)
  rw [skip,B.prec_zero,Code.id,B.pair_eq]
  exact ⟨_,_,(B.left_eq _ _).mpr rfl,(B.right_eq _ _).mpr rfl,(B.pair_unpair x).symm⟩

theorem rest_step (x i : N) : rest B x (B.S i) = B.right (rest B x i) := by
  apply B.functional _ _ _ _ (rest_spec _ _ _)
  rw [skip,B.prec_succ]
  refine ⟨_,rest_spec B x i,(B.comp_eq _ _ _ _).mpr ⟨_,?_,(B.right_eq _ _).mpr rfl⟩⟩
  exact (B.comp_eq _ _ _ _).mpr ⟨_,(B.right_eq _ _).mpr (B.right_pair _ _).symm,
    (B.right_eq _ _).mpr (B.right_pair _ _).symm⟩

theorem lookup (x i : N) : B.lookup (B.pair x i) = B.left (rest B x i) := by
  have l := (B.lookup_graph (B.pair x i) _).mpr rfl
  rw [Raw.lookupIndex,B.graph] at l
  apply B.functional _ _ _ _ l
  exact (B.comp_eq _ _ _ _).mpr ⟨_,rest_spec B x i,(B.left_eq _ _).mpr rfl⟩

variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {A : Raw (Tests V)} (P : PairGraph.Defines H A.pair)

def dropDigit (w u v : ℕ) : Formula :=
  let t := w+u+v+1
  .and (bel u w) (.and (bel v w) (bounded t w (P.form w t v u)))

def rule : Rule where
  init _ x v := .eq x v
  tick w _ u v := dropDigit P w u v
  initM _ _ _ := .eq _ _
  tickM _ _ _ _ := .both (.mem _ _) (.both (.mem _ _) (.bd _ _ (by omega) (P.small _ _ _ _)))
  initS _ _ _ _ h := by simp only [free] at h; omega
  tickS w x u v i h := by
    have a := P.slots w (w+u+v+1) v u i
    simp only [dropDigit,bounded,bel,free,forall_const] at h
    grind only

def ops (H : HeadData V) (A : Raw (Tests V)) : Ops (Old V) where
  start := Eq
  next _ u v := ∃ i : Num V, u = OldInduction.old H i ∧ v = OldInduction.old H (A.right i)

theorem read_tick {D : (Old V → Prop) → Prop} {σ : ℕ → Old V} {ζ : ℕ → Old V → Prop}
    (w u v : ℕ) (hw : σ w = wObj H) :
    (dropDigit P w u v).Real (part V) D σ ζ ↔ (ops H A).next (σ w) (σ u) (σ v) := by
  let t := w+u+v+1
  have a (i j k : Num V) (hu : σ u = OldInduction.old H i)
      (hv : σ v = OldInduction.old H j) :
      (P.form w t v u).Real (part V) D (update σ t (OldInduction.old H k)) ζ ↔
        A.pair k j = i := by
    let τ := update σ t (OldInduction.old H k)
    have m := (P.small w t v u).first
    refine ((P.form w t v u).forget_real m _ _ (fun _ => False) _ _).trans ?_
    refine Iff.trans ((Formula.forget_real _ m _ (fun _ => True) (fun _ => False)
      τ (fun _ _ => False)).symm) ?_
    refine P.spec _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      simp (disch := omega) [τ,t,hw,hu,hv,wObj,OldInduction.old]
  simp only [dropDigit,bounded,bel,Real,update_self,update_of_ne (show w ≠ w+u+v+1 by omega),hw]
  constructor
  · rintro ⟨m,n,b,k,g⟩
    obtain ⟨i,ei⟩ := NatPlus.numbers H (σ u) m
    obtain ⟨j,ej⟩ := NatPlus.numbers H (σ v) n
    obtain ⟨d,rfl⟩ := NatPlus.numbers H b k
    have b := (a i j d ei.symm ej.symm).mp g
    refine ⟨i,ei.symm,?_⟩
    rw [← b,A.right_pair]
    exact ej.symm
  · rintro ⟨i,eq,ev⟩
    refine ⟨eq.symm ▸ mem H i,ev.symm ▸ mem H _,_,mem H (A.left i),?_⟩
    exact (a i _ _ eq ev).mpr (A.pair_unpair i)

theorem reads : Reads (rule P) (part V) (wObj H) (ops H A) :=
  ⟨fun _ _ _ _ => Iff.rfl,fun a _ u v h => read_tick P a u v h⟩

variable (F : Frame V (fun _ => True))
  (z : ∀ x, ¬Tests V lessIndex x A.zero)
  (s : ∀ i j, ¬Tests V lessIndex j (A.S i) ↔ Tests V lessIndex i j)
  (mix : Mixed H A)

include P F z s mix in
theorem rest_cert (x i y : Num V) :
    Cert (part V) (ops H A) (wObj H) (OldInduction.old H x) (OldInduction.old H i)
      (OldInduction.old H y) ↔ rest A x i = y := by
  apply realize H F A z s mix (rule P) _ (reads P) x (rest A x)
  · refine ⟨Raw.runIndex skip,fun i j => ?_⟩
    rw [A.graph]
    exact ⟨A.functional _ _ _ _ (rest_spec A x i),fun h => h ▸ rest_spec A x i⟩
  · intro v
    rw [rest_zero]
    exact (OldInduction.old_inj H).eq_iff
  · intro j v
    rw [rest_step]
    constructor
    · rintro ⟨b,m,k⟩
      obtain rfl := (OldInduction.old_inj H) m
      exact ((OldInduction.old_inj H) k).symm
    · rintro rfl
      exact ⟨_,rfl,rfl⟩

def digit (w x y u : ℕ) :=
  let t := w+x+y+u+1
  bounded t w (.and (cert (rule P) w x y t)
    (bounded (t+1) w (P.form w u (t+1) t)))

theorem digit_matrix (w x y u : ℕ) : Matrix false (digit P w x y u) :=
  .bd _ _ (by omega) (.both (cert_matrix _ _ _ _ _) (.bd _ _ (by omega) (P.small _ _ _ _)))

theorem digit_slots (w x y u i : ℕ) (h : (digit P w x y u).free false i) :
    i = w ∨ i = x ∨ i = y ∨ i = u := by
  have a := cert_slots (rule P) w x y (w+x+y+u+1) i
  have b := P.slots w u (w+x+y+u+1+1) (w+x+y+u+1) i
  simp only [digit,bounded,bel,free,forall_const] at h
  grind only

include F z s mix in
theorem digit_real (w x y u : ℕ) (σ : ℕ → Old V) (i j k : Num V)
    (hw : (σ w).val = H.omega) (hx : (σ x).val = i.val)
    (hy : (σ y).val = j.val) (hu : (σ u).val = k.val) :
    (digit P w x y u).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
      A.lookup (A.pair i j) = k := by
  let t := w+x+y+u+1
  have eq : (∃ a, rest A i j = a ∧ ∃ b, A.pair k b = a) ↔ A.lookup (A.pair i j) = k := by
    rw [lookup]
    constructor
    · rintro ⟨_,rfl,b,e⟩
      rw [← e,A.left_pair]
    · rintro rfl
      exact ⟨_,rfl,_,A.pair_unpair _⟩
  apply Iff.trans _ eq
  rw [digit,bounded_num H _ _ _ (by omega) σ hw]
  refine exists_congr fun a => ?_
  let τ := update σ t (oldNum H a)
  have aw : τ w = wObj H := Subtype.ext (by
    simpa only [τ,wObj,update_of_ne (show w ≠ t by unfold t; omega)] using hw)
  have ax : τ x = OldInduction.old H i := Subtype.ext (by
    simpa only [τ,OldInduction.old,update_of_ne (show x ≠ t by unfold t; omega)] using hx)
  have ay : τ y = OldInduction.old H j := Subtype.ext (by
    simpa only [τ,OldInduction.old,update_of_ne (show y ≠ t by unfold t; omega)] using hy)
  have at' : τ t = OldInduction.old H a := by simp [τ,oldNum,OldInduction.old]
  have au : (τ u).val = k.val := by
    simpa only [τ,update_of_ne (show u ≠ t by unfold t; omega)] using hu
  rw [Real]
  refine and_congr ?_ ?_
  · rw [cert_real (ops H A) _ _ _ _ (show Reads (rule P) (part V) (τ w) _
        by rw [aw]; exact reads P)]
    change Cert (part V) _ (τ w) (τ x) (τ y) (τ t) ↔ _
    rw [aw,ax,ay,at']
    exact rest_cert P F z s mix _ _ _
  · rw [bounded_num H _ _ _ (by omega) τ (congrArg Subtype.val aw)]
    refine exists_congr fun b => P.spec _ _ _ _ _ k b a ?_ ?_ ?_ ?_
    · rw [update_of_ne (by omega),aw]; rfl
    · rw [update_of_ne (by omega)]; exact au
    · rw [update_self]; rfl
    · rw [update_of_ne (by omega),at']; rfl

noncomputable def definitionOf (H : HeadData V) (A : Raw (Tests V))
    (F : Frame V (fun _ => True))
    (z : ∀ x, ¬Tests V lessIndex x A.zero)
    (s : ∀ i j, ¬Tests V lessIndex j (A.S i) ↔ Tests V lessIndex i j)
    (law : PA.PairLaw A (PA.numbers A)) (mix : Mixed H A) :
    Defines H (fun v i => A.lookup (A.pair v i)) :=
  let plus : Defines H (PA.numbers A).plus :=
    ⟨add,add_matrix,add_slots,fun w x y u σ => add_real H F A z s mix (σ := σ) w x y u⟩
  let times : Defines H (PA.numbers A).times :=
    ⟨mul,mul_matrix,mul_slots,fun w x y u σ => mul_real H F A z s mix (σ := σ) w x y u⟩
  let P := binary H F A law plus times
  ⟨digit P,digit_matrix P,digit_slots P,digit_real P F z s mix⟩

#print axioms rest_cert
#print axioms digit_real
#print axioms definitionOf

end OmegaY.PTO.Gap.Thin.TupleLookup
