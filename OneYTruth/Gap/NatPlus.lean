import OneYTruth.Gap.OldInduction

/-!
# Recursion certificates in the head

A witness is a set of pairs closed backwards under the recursion.
Only predecessor and successor steps are used, even for nonstandard
arguments. The comparison with the external program predicates isolates
the required mixed induction instances.
-/

namespace OmegaY.PTO.Gap.Thin.NatPlus
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Reduct Formula
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

structure Rule where
  init : ℕ → ℕ → ℕ → Formula
  tick : ℕ → ℕ → ℕ → ℕ → Formula
  initM : ∀ w x v, Matrix false (init w x v)
  tickM : ∀ w x u v, Matrix false (tick w x u v)
  initS : ∀ w x v i, (init w x v).free false i → i = w ∨ i = x ∨ i = v
  tickS : ∀ w x u v i, (tick w x u v).free false i → i = w ∨ i = x ∨ i = u ∨ i = v

structure Ops (U : Type) where
  start : U → U → Prop
  next : U → U → U → Prop

structure Reads (r : Rule) (V : ℕ → U → U → Prop) (w : U) (o : Ops U) : Prop where
  init : ∀ {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} (a x v), σ a = w →
    ((r.init a x v).Real V D σ ζ ↔ o.start (σ x) (σ v))
  tick : ∀ {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} (a x u v), σ a = w →
    ((r.tick a x u v).Real V D σ ζ ↔ o.next (σ x) (σ u) (σ v))

def valid (r : Rule) (f w x : ℕ) : Formula :=
  let i := f+w+x+1
  let v := i+1
  let j := i+2
  let u := i+3
  .all i (.all v (.imp (.and (bel i w) (.and (bel v w) (Graph.entry f i v)))
    (alt (.and (Index.zero i) (r.init w x v))
      (bounded j w (bounded u w (.and (Check.succOf j i)
        (.and (Graph.entry f j u) (r.tick w x u v))))))))

def cert (r : Rule) (w x y z : ℕ) : Formula :=
  let f := w+x+y+z+1
  .ex f (.and (Graph.entry f y z) (valid r f w x))

def Good (V : ℕ → U → U → Prop) (o : Ops U) (f w x : U) :=
  ∀ i v, Mem V i w ∧ Mem V v w ∧ Graph.Entry V f i v →
    (Index.Zero V i ∧ o.start x v) ∨
    ∃ j, Mem V j w ∧ ∃ u, Mem V u w ∧ Check.Succ V j i ∧ Graph.Entry V f j u ∧ o.next x u v

def Cert (V : ℕ → U → U → Prop) (o : Ops U) (w x y z : U) :=
  ∃ f, Graph.Entry V f y z ∧ Good V o f w x

variable {r : Rule} {o : Ops U}

theorem valid_matrix (r : Rule) (f w x : ℕ) : Matrix false (valid r f w x) :=
  Val.all_matrix _ (Val.all_matrix _ (Val.imp_matrix
    (.both (.mem _ _) (.both (.mem _ _) (Pure.entry_matrix _ _ _)))
    (Val.alt_matrix (.both (Val.empty_matrix _) (r.initM _ _ _))
      (.bd _ _ (by omega) (.bd _ _ (by omega) (.both (Pure.succ_matrix _ _)
        (.both (Pure.entry_matrix _ _ _) (r.tickM _ _ _ _))))))))

theorem cert_matrix (r : Rule) (w x y z : ℕ) : Matrix false (cert r w x y z) :=
  .exists' _ rfl (.both (Pure.entry_matrix _ _ _) (valid_matrix _ _ _ _))

theorem zero_slots (x i : ℕ) (h : (Index.zero x).free false i) : i = x := by
  simp [Index.zero,Formula.all,bel,free] at h
  omega

theorem valid_slots (r : Rule) (f w x i : ℕ) (h : (valid r f w x).free false i) :
    i = f ∨ i = w ∨ i = x := by
  simp only [valid,Formula.all,Formula.imp,bounded,bel,free,alt,forall_const] at h
  rcases h with ⟨_,_,((e|e)|((e|e)|e))|((e|e)|⟨_,(e|e)|⟨_,(e|e)|(e|(e|e))⟩⟩)⟩
  all_goals first
    | omega
    | have t := Pure.entry_slots _ _ _ _ e; omega
    | have t := zero_slots _ _ e; omega
    | have t := Pure.succ_slots _ _ _ e; omega
    | have t := r.initS _ _ _ _ e; omega
    | have t := r.tickS _ _ _ _ _ e; omega

theorem cert_slots (r : Rule) (w x y z i : ℕ) (h : (cert r w x y z).free false i) :
    i = w ∨ i = x ∨ i = y ∨ i = z := by
  simp only [cert,free,forall_const] at h
  rcases h with ⟨_,h|h⟩
  · have := Pure.entry_slots _ _ _ _ h
    omega
  · have := valid_slots r _ _ _ _ h
    omega

theorem valid_real (o : Ops U) (f w x : ℕ) (h : Reads r V (σ w) o) :
    (valid r f w x).Real V D σ ζ ↔ Good V o (σ f) (σ w) (σ x) := by
  simp (disch := first | omega | simp (disch := omega) only [update_of_ne]) only
    [valid,Good,real_all,real_imp,Real,real_alt,bounded,bel,Mem,Graph.entry_real,
      Index.zero_real,Check.succ_real,h.init,h.tick,update_self,update_of_ne]

theorem cert_real (o : Ops U) (w x y z : ℕ) (h : Reads r V (σ w) o) :
    (cert r w x y z).Real V D σ ζ ↔ Cert V o (σ w) (σ x) (σ y) (σ z) := by
  rw [cert,Real,Cert]
  refine exists_congr fun f => ?_
  rw [Real,Graph.entry_real,valid_real o _ _ _ (by rw [update_of_ne (by omega)]; exact h)]
  simp (disch := omega) only [update_self,update_of_ne]

theorem singleton (M : Head.Model V) (x y : U) :
    ∃ f, ∀ i v, Graph.Entry V f i v ↔ i = x ∧ v = y := by
  obtain ⟨p,hp⟩ := Image.pair M x y
  obtain ⟨f,hf⟩ := Image.double M p p
  refine ⟨f,fun i v => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,t⟩
    obtain rfl := ((hf z).mp m).elim id id
    exact t.injective hp
  · rintro ⟨rfl,rfl⟩
    exact ⟨p,(hf _).mpr (.inl rfl),hp⟩

theorem extend (M : Head.Model V) (g x y : U) :
    ∃ f, ∀ i v, Graph.Entry V f i v ↔ Graph.Entry V g i v ∨ i = x ∧ v = y := by
  obtain ⟨s,hs⟩ := singleton M x y
  obtain ⟨t,ht⟩ := Image.double M g s
  have q := M.union (fun _ => t) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,
    update_self,update_of_ne] at q
  obtain ⟨f,hf⟩ := q
  refine ⟨f,fun i v => ?_⟩
  rw [← hs]
  constructor
  · rintro ⟨z,m,l⟩
    obtain ⟨b,h,k⟩ := (hf z).mp m
    rcases (ht b).mp h with rfl|rfl
    · exact .inl ⟨z,k,l⟩
    · exact .inr ⟨z,k,l⟩
  · rintro (⟨z,m,l⟩|⟨z,m,l⟩)
    · exact ⟨z,(hf _).mpr ⟨g,(ht g).mpr (.inl rfl),m⟩,l⟩
    · exact ⟨z,(hf _).mpr ⟨s,(ht s).mpr (.inr rfl),m⟩,l⟩

open OldInduction
variable (H : HeadData V) (F : Frame V (fun _ => True)) (R : Raw (Tests V))
  (zero : ∀ x, ¬Tests V lessIndex x R.zero)
  (step : ∀ i j, ¬Tests V lessIndex j (R.S i) ↔ Tests V lessIndex i j)

/-- Allow the graph of a PA program as one extra parameter in a
number-induction instance. This proviso is not a consequence asserted
here of arithmetic comprehension alone. -/
def Mixed (H : HeadData V) (R : Raw (Tests V)) : Prop :=
  ∀ (f : Num V → Num V), (∃ a t, ∀ i j, Tests V t (R.pair a i) j ↔ f i = j) →
  ∀ (p : Formula), Matrix false p → ∀ (σ : ℕ → Old V) (P : Num V → Num V → Prop),
    (∀ x y, p.Real (part V) (fun _ => True) (update (update σ 0 (OldInduction.old H x)) 1 (OldInduction.old H y))
      (fun _ _ => False) ↔ P x y) →
    P R.zero (f R.zero) → (∀ x, P x (f x) → P (R.S x) (f (R.S x))) → ∀ i, P i (f i)

def wObj (H : HeadData V) : Old V := ⟨H.omega,H.shared⟩

theorem mem (x : Num V) : Mem (part V) (OldInduction.old H x) (wObj H) :=
  (H.numbers _).mp x.property

theorem numbers (t : Old V) (h : Mem (part V) t (wObj H)) : ∃ i, OldInduction.old H i = t :=
  ⟨⟨t.val,(H.numbers _).mpr h⟩,rfl⟩

variable (mix : Mixed H R)


include F zero step mix in
theorem realize (r : Rule) (O : Ops (Old V)) (rd : Reads r (part V) (wObj H) O)
    (a : Num V) (f : Num V → Num V)
    (code : ∃ t, ∀ i j, Tests V t (R.pair a i) j ↔ f i = j)
    (base : ∀ v, O.start (OldInduction.old H a) (OldInduction.old H v) ↔ f R.zero = v)
    (tick : ∀ i v, O.next (OldInduction.old H a) (OldInduction.old H (f i)) (OldInduction.old H v) ↔ f (R.S i) = v)
    (i v : Num V) :
    Cert (part V) O (wObj H) (OldInduction.old H a) (OldInduction.old H i) (OldInduction.old H v) ↔ f i = v := by
  let C := Cert (part V) O (wObj H) (OldInduction.old H a)
  let P := fun x y : Num V => ∀ z : Num V, C (OldInduction.old H x) (OldInduction.old H z) ↔ y = z
  let p : Formula := .all 2 (.imp (bel 2 3) (iffF (cert r 3 4 0 2) (.eq 1 2)))
  let env := update (fun _ : ℕ => wObj H) 4 (OldInduction.old H a)
  have pm : Matrix false p := Val.all_matrix _ (Val.imp_matrix (.mem _ _)
    (Val.iff_matrix (cert_matrix _ _ _ _ _) (.eq _ _)))
  have spec (x y : Num V) :
      p.Real (part V) (fun _ => True) (update (update env 0 (OldInduction.old H x)) 1 (OldInduction.old H y))
        (fun _ _ => False) ↔ P x y := by
    simp (disch := decide) only [p,real_all,real_imp,real_iffF,bel,Real,update_self,
      update_of_ne,env]
    have rel (t : Old V) := cert_real (V := part V) (D := fun _ => True) (ζ := fun _ _ => False)
      (r := r) (σ := update (update (update env 0 (OldInduction.old H x)) 1 (OldInduction.old H y)) 2 t)
      O 3 4 0 2 (by simp [env]; exact rd)
    simp (disch := decide) only [env,update_self,update_of_ne] at rel
    simp_rw [rel]
    constructor
    · exact fun h z => (h _ (mem H z)).trans (old_inj H).eq_iff
    · intro h t ht
      obtain ⟨z,rfl⟩ := numbers H t ht
      exact (h z).trans (old_inj H).eq_iff.symm
  obtain ⟨t,ct⟩ := code
  have pos (x : Num V) : Tests V lessIndex x (R.S x) := by
    have l := (osucc H F R step x (R.S x)).mpr rfl
    exact (F.order _ _).mp ((l _).mpr (.inr rfl))
  have inj : Injective R.S := by
    letI := Canonical.numOrder H
    intro x y e
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact (step x y).mpr ((F.order _ _).mp l) (e.symm ▸ pos y)
    · exact (step y x).mpr ((F.order _ _).mp l) (e ▸ pos x)
  suffices h : ∀ i, P i (f i) from h i v
  apply mix f ⟨a,t,ct⟩ p pm env P spec
  · intro z
    constructor
    · rintro ⟨s,h,g⟩
      rcases g _ _ ⟨mem H _,mem H _,h⟩ with h|⟨j,m,_,_,d,_⟩
      · exact (base z).mp h.2
      obtain ⟨u,rfl⟩ := numbers H j m
      have e := (osucc H F R step u _).mp d
      exact (zero u (e.symm ▸ pos u)).elim
    · rintro rfl
      obtain ⟨s,h⟩ := singleton H.model (OldInduction.old H R.zero) (OldInduction.old H (f R.zero))
      refine ⟨s,(h _ _).mpr ⟨rfl,rfl⟩,?_⟩
      rintro x y ⟨_,_,l⟩
      obtain ⟨rfl,rfl⟩ := (h x y).mp l
      exact .inl ⟨(ozero H F R zero _).mpr rfl,(base _).mpr rfl⟩
  · intro x ih z
    constructor
    · rintro ⟨s,h,g⟩
      rcases g _ _ ⟨mem H _,mem H _,h⟩ with h|⟨j,m,u,n,d,e,b⟩
      · have eq := (ozero H F R zero _).mp h.1
        exact (zero x (eq ▸ pos x)).elim
      obtain ⟨j,rfl⟩ := numbers H j m
      obtain ⟨u,rfl⟩ := numbers H u n
      have eq := inj ((osucc H F R step j _).mp d)
      subst j
      have eq' := (ih u).mp ⟨s,e,g⟩
      subst u
      exact (tick x z).mp b
    · rintro rfl
      obtain ⟨s,h,g⟩ := (ih _).mpr rfl
      obtain ⟨s',h'⟩ := extend H.model s (OldInduction.old H (R.S x)) (OldInduction.old H (f (R.S x)))
      refine ⟨s',(h' _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      rintro b u ⟨m,n,l⟩
      rcases (h' _ _).mp l with e|⟨rfl,rfl⟩
      · rcases g b u ⟨m,n,e⟩ with r|⟨j,mj,z,mz,d,m',t'⟩
        · exact .inl r
        exact .inr ⟨j,mj,z,mz,d,(h' _ _).mpr (.inl m'),t'⟩
      exact .inr ⟨_,mem H x,_,mem H (f x),(osucc H F R step _ _).mpr rfl,
        (h' _ _).mpr (.inl h),(tick _ _).mpr rfl⟩

def plusRule : Rule where
  init _ x v := .eq x v
  tick _ _ u v := Check.succOf u v
  initM _ _ _ := .eq _ _
  tickM _ _ _ _ := Pure.succ_matrix _ _
  initS _ _ _ _ h := by simp only [free] at h; omega
  tickS _ _ _ _ _ h := .inr (.inr (Pure.succ_slots _ _ _ h))

def Plus (V : ℕ → U → U → Prop) : Ops U where
  start := Eq
  next _ := Check.Succ V

theorem plus_reads (V : ℕ → U → U → Prop) (w : U) : Reads plusRule V w (Plus V) :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Check.succ_real _ _⟩

def add := cert plusRule

theorem add_matrix (w x y z : ℕ) : Matrix false (add w x y z) := cert_matrix _ _ _ _ _

theorem add_slots (w x y z i : ℕ) (h : (add w x y z).free false i) :
    i = w ∨ i = x ∨ i = y ∨ i = z := cert_slots _ _ _ _ _ i h

include F zero step mix in
theorem plus_eq (a i v : Num V) :
    Cert (part V) (Plus (part V)) (wObj H) (OldInduction.old H a) (OldInduction.old H i) (OldInduction.old H v) ↔
      (PA.numbers R).plus a i = v := by
  apply realize H F R zero step mix plusRule _ (plus_reads _ _) a ((PA.numbers R).plus a)
  · refine ⟨Raw.runIndex PA.add,fun i j => ?_⟩
    rw [R.graph]
    exact ⟨R.functional _ _ _ _ ((PA.numbers R).add_eval a i),
      fun h => h ▸ (PA.numbers R).add_eval a i⟩
  · intro u
    rw [PA.Arithmetic.add_zero]
    exact (old_inj H).eq_iff
  · intro j u
    rw [PA.Arithmetic.add_step]
    exact (osucc H F R step _ _).trans eq_comm

def mulRule : Rule where
  init _ _ v := Index.zero v
  tick w x u v := add w u x v
  initM _ _ _ := Val.empty_matrix _
  tickM _ _ _ _ := add_matrix _ _ _ _
  initS _ _ _ _ h := .inr (.inr (zero_slots _ _ h))
  tickS _ _ _ _ _ h := by have := add_slots _ _ _ _ _ h; omega

def Times (V : ℕ → U → U → Prop) (w : U) : Ops U where
  start _ := Index.Zero V
  next x u v := Cert V (Plus V) w u x v

theorem mul_reads (V : ℕ → U → U → Prop) (w : U) : Reads mulRule V w (Times V w) := by
  constructor
  · intro D σ ζ a x v hw
    exact Index.zero_real _
  · intro D σ ζ a x u v hw
    subst w
    exact cert_real _ _ _ _ _ (plus_reads _ _)

def mul := cert mulRule

theorem mul_matrix (w x y z : ℕ) : Matrix false (mul w x y z) := cert_matrix _ _ _ _ _

theorem mul_slots (w x y z i : ℕ) (h : (mul w x y z).free false i) :
    i = w ∨ i = x ∨ i = y ∨ i = z := cert_slots _ _ _ _ _ i h

include F zero step mix in
theorem times_eq (a i v : Num V) :
    Cert (part V) (Times (part V) (wObj H)) (wObj H) (OldInduction.old H a) (OldInduction.old H i) (OldInduction.old H v) ↔
      (PA.numbers R).times a i = v := by
  apply realize H F R zero step mix mulRule _ (mul_reads _ _) a ((PA.numbers R).times a)
  · refine ⟨Raw.runIndex PA.mul,fun i j => ?_⟩
    rw [R.graph]
    exact ⟨R.functional _ _ _ _ ((PA.numbers R).mul_eval a i),
      fun h => h ▸ (PA.numbers R).mul_eval a i⟩
  · intro u
    rw [PA.Arithmetic.mul_zero]
    exact (ozero H F R zero u).trans eq_comm
  · intro j u
    rw [PA.Arithmetic.mul_step]
    exact plus_eq H F R zero step mix _ _ _

variable {σ : ℕ → Old V} {D : (Old V → Prop) → Prop} {ζ : ℕ → Old V → Prop}
include F zero step mix

theorem add_real (w x y z : ℕ) (i j k : Num V)
    (hw : (σ w).val = H.omega) (hx : (σ x).val = i.val)
    (hy : (σ y).val = j.val) (hz : (σ z).val = k.val) :
    (add w x y z).Real (part V) D σ ζ ↔ (PA.numbers R).plus i j = k := by
  rw [add,cert_real _ _ _ _ _ (plus_reads _ _),show σ w = wObj H from Subtype.ext hw,
    show σ x = OldInduction.old H i from Subtype.ext hx,show σ y = OldInduction.old H j from Subtype.ext hy,
    show σ z = OldInduction.old H k from Subtype.ext hz]
  exact plus_eq H F R zero step mix _ _ _

theorem mul_real (w x y z : ℕ) (i j k : Num V)
    (hw : (σ w).val = H.omega) (hx : (σ x).val = i.val)
    (hy : (σ y).val = j.val) (hz : (σ z).val = k.val) :
    (mul w x y z).Real (part V) D σ ζ ↔ (PA.numbers R).times i j = k := by
  rw [mul,cert_real _ _ _ _ _ (mul_reads _ _),show σ w = wObj H from Subtype.ext hw,
    show σ x = OldInduction.old H i from Subtype.ext hx,show σ y = OldInduction.old H j from Subtype.ext hy,
    show σ z = OldInduction.old H k from Subtype.ext hz]
  exact times_eq H F R zero step mix _ _ _

#print axioms realize
#print axioms add_real
#print axioms mul_real

end OmegaY.PTO.Gap.Thin.NatPlus
