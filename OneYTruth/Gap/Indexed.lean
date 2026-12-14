import OneYTruth.Gap.BareNumbers

/-! Pure recursion certificates with the predecessor index available in the step. -/
namespace OmegaY.PTO.Gap.Thin.Indexed
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Reduct Formula BareNumbers
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

structure Rule where
  init : ℕ → ℕ → ℕ → Formula
  tick : ℕ → ℕ → ℕ → ℕ → ℕ → Formula
  initM : ∀ w x v, Matrix false (init w x v)
  tickM : ∀ w x j u v, Matrix false (tick w x j u v)
  initS : ∀ w x v i, (init w x v).free false i → i = w ∨ i = x ∨ i = v
  tickS : ∀ w x j u v i, (tick w x j u v).free false i → i = w ∨ i = x ∨ i = j ∨ i = u ∨ i = v

structure Ops (U : Type) where
  start : U → U → Prop
  next : U → U → U → U → Prop

structure Reads (r : Rule) (V : ℕ → U → U → Prop) (w : U) (o : Ops U) : Prop where
  init : ∀ {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} (a x v), σ a = w →
    ((r.init a x v).Real V D σ ζ ↔ o.start (σ x) (σ v))
  tick : ∀ {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop} (a x j u v), σ a = w →
    ((r.tick a x j u v).Real V D σ ζ ↔ o.next (σ x) (σ j) (σ u) (σ v))

def valid (r : Rule) (f w x : ℕ) : Formula :=
  let i := f+w+x+1
  let v := i+1
  let j := i+2
  let u := i+3
  .all i (.all v (.imp (.and (bel i w) (.and (bel v w) (Graph.entry f i v)))
    (alt (.and (Index.zero i) (r.init w x v))
      (bounded j w (bounded u w (.and (Check.succOf j i)
        (.and (Graph.entry f j u) (r.tick w x j u v))))))))

def cert (r : Rule) (w x y z : ℕ) : Formula :=
  let f := w+x+y+z+1
  .ex f (.and (Graph.entry f y z) (valid r f w x))

def Good (V : ℕ → U → U → Prop) (o : Ops U) (f w x : U) :=
  ∀ i v, Mem V i w ∧ Mem V v w ∧ Graph.Entry V f i v →
    (Index.Zero V i ∧ o.start x v) ∨
    ∃ j, Mem V j w ∧ ∃ u, Mem V u w ∧ Check.Succ V j i ∧ Graph.Entry V f j u ∧ o.next x j u v

def Cert (V : ℕ → U → U → Prop) (o : Ops U) (w x y z : U) :=
  ∃ f, Graph.Entry V f y z ∧ Good V o f w x

variable {r : Rule} {o : Ops U}

theorem valid_matrix (r : Rule) (f w x : ℕ) : Matrix false (valid r f w x) :=
  Val.all_matrix _ (Val.all_matrix _ (Val.imp_matrix
    (.both (.mem _ _) (.both (.mem _ _) (Pure.entry_matrix _ _ _)))
    (Val.alt_matrix (.both (Val.empty_matrix _) (r.initM _ _ _))
      (.bd _ _ (by omega) (.bd _ _ (by omega) (.both (Pure.succ_matrix _ _)
        (.both (Pure.entry_matrix _ _ _) (r.tickM _ _ _ _ _))))))))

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
    | have t := r.tickS _ _ _ _ _ _ e; omega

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


variable (H : HeadData V) (N : Naturals H)
local notation "ι" => OldInduction.old H

def Computed (H : HeadData V) (O : Ops (Old V)) (a i v : Num V) :=
  Cert (part V) O (NatPlus.wObj H) (OldInduction.old H a) (OldInduction.old H i) (OldInduction.old H v)

variable (O : Ops (Old V))

include N in
theorem computed_zero (a v : Num V) :
    Computed H O a N.zero v ↔ O.start (ι a) (ι v) := by
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,_,_,d,_⟩
    · exact t.2
    obtain ⟨u,rfl⟩ := NatPlus.numbers H j m
    exact (N.ne_zero u ((N.succ_spec u _).mp d).symm).elim
  · intro b
    obtain ⟨s,c⟩ := NatPlus.singleton H.model (ι N.zero) (ι v)
    refine ⟨s,(c _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rintro x y ⟨_,_,l⟩
    obtain ⟨rfl,rfl⟩ := (c x y).mp l
    exact .inl ⟨(N.zero_spec _).mpr rfl,b⟩

include N in
theorem computed_step (a i v : Num V) :
    Computed H O a (N.S i) v ↔ ∃ u, Computed H O a i u ∧ O.next (ι a) (ι i) (ι u) (ι v) := by
  constructor
  · rintro ⟨s,l,g⟩
    rcases g _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,l⟩ with t|⟨j,m,u,n,d,e,b⟩
    · exact (N.ne_zero i ((N.zero_spec _).mp t.1)).elim
    obtain ⟨j,rfl⟩ := NatPlus.numbers H j m
    obtain ⟨u,rfl⟩ := NatPlus.numbers H u n
    have eq := N.inj ((N.succ_spec j _).mp d)
    subst j
    exact ⟨u,⟨s,e,g⟩,b⟩
  · rintro ⟨u,⟨s,l,g⟩,t⟩
    obtain ⟨s',c⟩ := NatPlus.extend H.model s (ι (N.S i)) (ι v)
    refine ⟨s',(c _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    rintro x y ⟨m,n,b⟩
    rcases (c _ _).mp b with e|⟨rfl,rfl⟩
    · rcases g x y ⟨m,n,e⟩ with r|⟨j,mj,z,mz,d,m',t'⟩
      · exact .inl r
      exact .inr ⟨j,mj,z,mz,d,(c _ _).mpr (.inl m'),t'⟩
    exact .inr ⟨_,NatPlus.mem H i,_,NatPlus.mem H u,(N.succ_spec _ _).mpr rfl,
      (c _ _).mpr (.inl l),t⟩


end OmegaY.PTO.Gap.Thin.Indexed
