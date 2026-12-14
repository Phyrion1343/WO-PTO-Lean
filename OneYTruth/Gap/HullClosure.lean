import OneYTruth.Gap.RowQuery
import OneYTruth.Gap.BareNumbers
import OneYTruth.Gap.HeadBackground
import OneYTruth.Gap.ValAbsolute

/-!
# Closing rows by a countable family of initial segments

A graph of enumerations of increasing old segments is enough. Flatten
it by bounded separation over the transitive head. The first ordinal
missed by that enumeration is the union of the segments. Even for an
internally finite tuple of nonstandard width its entries below the
union have a maximum if nonempty. This last step uses induction on a
pure formula in the head. No well-foundedness of the external orders
and no graph evaluating arbitrary selector terms is assumed.
-/
namespace OmegaY.PTO.Gap.Thin.HullClosure
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function InternalHull
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {k r : ℕ} {A : Raw (Tests V)} {δ : Axis H}

section Maxima

/-- The first argument is the prefix length. The candidate is required
to occur in that prefix, which avoids any need for an ambient bound. -/
def occ (y : ℕ) : Formula := bounded 5 0 (Graph.entry 4 5 y)

def maxFormula : Formula :=
  alt (.neg (bounded 6 3 (occ 6)))
    (bounded 6 3 (.and (occ 6) (.neg (bounded 7 3 (.and (occ 7) (bel 6 7))))))

theorem occ_small (y : ℕ) : Matrix false (occ y) :=
  .bd _ _ (by decide) (Pure.entry_matrix _ _ _)

theorem max_small : Matrix false maxFormula :=
  Val.alt_matrix (.neg (.bd _ _ (by decide) (occ_small _)))
    (.bd _ _ (by decide) (.both (occ_small _)
      (.neg (.bd _ _ (by decide) (.both (occ_small _) (.mem _ _))))))

def Appears (H : HeadData V) (t : Old V) (m : Num V) (y : Old V) :=
  ∃ j : Old V, Mem (part V) j (OldInduction.old H m) ∧ Graph.Entry (part V) t j y

def HasMax (H : HeadData V) (t d : Old V) (m : Num V) :=
  (¬ ∃ y, Mem (part V) y d ∧ Appears H t m y) ∨
  ∃ y, Mem (part V) y d ∧ Appears H t m y ∧
    ¬ ∃ z, Mem (part V) z d ∧ Appears H t m z ∧ Mem (part V) y z

theorem hasMax (H : HeadData V) (t d : Old V) (hd : Head.Ord (part V) d)
    {n : Num V} (dom : Graph.OnDomain V t.val n.val) :
    ∀ m, HasMax H t d m := by
  let N := BareNumbers.numbers H
  let σ := update (fun _ : ℕ => d) 4 t
  have spec (m : Num V) : maxFormula.Real (part V) (fun _ => True)
      (update σ 0 (OldInduction.old H m)) (fun _ _ => False) ↔ HasMax H t d m := by
    simp (disch := decide) only [maxFormula,occ,σ,HasMax,Appears,real_alt,Real,
      Graph.entry_real,bel,bounded,Mem,update_self,update_of_ne]
  apply BareNumbers.induction H N maxFormula max_small σ _ spec
  · left
    rintro ⟨y,_,j,b,_⟩
    exact (N.zero_spec _).mpr rfl j b
  intro m ih
  have prev (y : Old V) (l : Appears H t m y) : Appears H t (N.S m) y := by
    obtain ⟨j,mj,e⟩ := l
    exact ⟨j,((N.succ_spec m _).mpr rfl j).mpr (.inl mj),e⟩
  have next (y : Old V) (l : Appears H t (N.S m) y) :
      Appears H t m y ∨ Graph.Entry (part V) t (OldInduction.old H m) y := by
    obtain ⟨j,mj,e⟩ := l
    rcases ((N.succ_spec m _).mpr rfl j).mp mj with h|rfl
    · exact .inl ⟨j,h,e⟩
    · exact .inr e

  have only (y z : Old V) (b : Mem (part V) y z)
      (p : Graph.Entry (part V) t (OldInduction.old H m) y)
      (q : Graph.Entry (part V) t (OldInduction.old H m) z) : False := by
    have eq := dom.single ((Image.entry_part H _ _ _).mp p) ((Image.entry_part H _ _ _).mp q)
    obtain rfl := Subtype.ext eq
    exact irreflexive H y.val b
  rcases ih with h|⟨x,hx,cx,u⟩
  · by_cases g : ∃ y, Mem (part V) y d ∧ Appears H t (N.S m) y
    · obtain ⟨y,hy,cy⟩ := g
      refine .inr ⟨y,hy,cy,?_⟩
      rintro ⟨z,hz,cz,l⟩
      exact only _ _ l ((next _ cy).resolve_left fun e => h ⟨_,hy,e⟩)
        ((next _ cz).resolve_left fun e => h ⟨_,hz,e⟩)
    · exact .inl g
  right
  by_cases g : ∃ y, Mem (part V) y d ∧ Appears H t (N.S m) y ∧ Mem (part V) x y
  · obtain ⟨y,hy,cy,xy⟩ := g
    refine ⟨y,hy,cy,?_⟩
    rintro ⟨z,hz,cz,l⟩
    exact only _ _ l ((next _ cy).resolve_left fun e => u ⟨_,hy,e,xy⟩)
      ((next _ cz).resolve_left fun e => u ⟨_,hz,e,hd.2 z hz y l x xy⟩)
  · exact ⟨x,hx,prev _ cx,g⟩

/-- Arbitrary internal tuples, including non-increasing ones. -/
theorem peak (l : δ < a H) :
    letI := numOrder H
    ∀ {n : Num V} {f : Tuple n (Axis H)}, TupleCode.Coded H n f →
      (∃ j, f j < δ) → ∃ i, f i < δ ∧ ∀ j, f j < δ → f j ≤ f i := by
  letI := numOrder H
  rintro n f ⟨t,dom,s⟩ ⟨j,hj⟩
  let d := TupleCode.att δ l
  have eq (x : Old V) : Appears H t n x ↔ ∃ i, (f i).val = x.val := by
    constructor
    · rintro ⟨u,p,e⟩
      let m : Num V := ⟨u.val,OldInduction.down H n u p⟩
      let i : Ix n := ⟨m,p⟩
      exact ⟨i,dom.single (s i) ((Image.entry_part H _ _ _).mp e)⟩
    · rintro ⟨i,h⟩
      exact ⟨OldInduction.old H i.val,i.property,
        (Image.entry_part H _ _ _).mpr (h ▸ s i)⟩
  have atj (u : Ix n) (h : f u < δ) : ∃ x : Old V, Mem (part V) x d ∧
      Appears H t n x ∧ x.val = (f u).val := by
    let y := TupleCode.att (f u) (h.trans l)
    exact ⟨y,h,(eq y).mpr ⟨u,rfl⟩,rfl⟩
  rcases hasMax H t d (TupleCode.at_ord _ _) dom n with g|⟨x,hx,p,r⟩
  · obtain ⟨y,b,c,_⟩ := atj _ hj
    exact (g ⟨_,b,c⟩).elim
  obtain ⟨i,e⟩ := (eq x).mp p
  refine ⟨i,(Axis.lt_iff _ _).mpr (e.symm ▸ (show Mem V x.val δ.val from hx)),?_⟩
  intro u h
  obtain ⟨y,b,c,w⟩ := atj _ h
  apply le_of_not_gt
  intro v
  apply r
  refine ⟨y,b,c,?_⟩
  change Mem V x.val y.val
  rw [← e,w]
  exact v

end Maxima

/-- Every ordinal prefix is enumerated by a head object. One outer
graph gives access to these enumerations by internal number index. -/
structure Listed (H : HeadData V) (b : Num V → Axis H) where
  graph : U
  spec : ∀ i : Num V, ∃ g : Old V, Graph.Surj V g.val H.omega (b i).val ∧
    ∀ z : Old V, Graph.Entry V graph i.val z.val ↔ z = g

section Flatten
open HeadBackground (base)

theorem pair_mem (H : HeadData V) (f x y : U) :
    Mem V ((base H).pair x y) f ↔ Graph.Entry V f x y := by
  constructor
  · exact fun h => ⟨_,h,(base H).pair_spec x y⟩
  · rintro ⟨z,h,p⟩
    rw [(base H).pair_eq p] at h
    exact h

theorem pair_old (H : HeadData V) (i : Num V) (y : U) (h : Mem V y H.height) :
    Mem V ((base H).pair i.val y) H.carrier := by
  let u := OldInduction.old H i
  let v : Old V := ⟨y,((H.ordinals _).mp h).1⟩
  obtain ⟨p,e⟩ := Image.pair H.model u v
  have q : p.val = (base H).pair i.val y :=
    (base H).pair_eq ((Image.pair_part H p u v).mp e)
  rw [← q]
  exact (H.old _).mp p.property


/-- A bounded formula defining the flattened graph on the carrier. -/
def graphTest : Formula :=
  bounded 8 14 (bounded 9 15 (.and (Val.Bounded.ordered 0 8 9)
    (bounded 10 14 (bounded 11 14 (bounded 12 1
      (.and (Delta.entry 16 8 10) (.and (Delta.entry 17 8 11)
        (.and (Delta.entry 18 10 12) (Delta.entry 12 11 9)))))))))

theorem graphSmall :
    Matrix true (graphTest) :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.both
    (Val.Bounded.ordered_small (.inl rfl)) (.bd _ _ (by decide) (.bd _ _ (by decide)
      (.bd _ _ (by decide) (.both (Delta.entry_small (.inr (by decide)))
        (.both (Delta.entry_small (.inr (by decide)))
          (.both (Delta.entry_small (.inr (by decide)))
            (Delta.entry_small (.inr (by decide)))))))))))

def Flat (H : HeadData V) (P : Enumeration.Projections V) (G z : U) :=
  ∃ x, Mem V x H.omega ∧ ∃ y, Mem V y H.height ∧ Graph.Pair V z x y ∧
    ∃ i, Mem V i H.omega ∧ ∃ j, Mem V j H.omega ∧ ∃ g, Mem V g H.carrier ∧
      Graph.Entry V P.l x i ∧ Graph.Entry V P.r x j ∧
      Graph.Entry V G i g ∧ Graph.Entry V g j y

theorem flat_graph (H : HeadData V) (P : Enumeration.Projections V) (G : U) :
    ∃ f, ∀ z, Mem V z f ↔ Mem V z H.carrier ∧ Flat H P G z := by
  let σ := update (update (update (update (update (fun _ : ℕ => H.carrier) 14 H.omega)
    15 H.height) 16 P.l) 17 P.r) 18 G
  have c : ¬(graphTest).free false 2 := by
    simp [graphTest,Val.Bounded.ordered,Delta.entry,Delta.dbl,bounded,bel,alt,free]
  obtain ⟨f,hf⟩ := separate H _ graphSmall c σ
  refine ⟨f,fun z => ?_⟩
  rw [hf]
  simp (disch := first | decide | unfold Delta.Clean; omega) only [σ,graphTest,Flat,
    Val.Bounded.ordered_real,Delta.entry_real,bounded,Real,bel,Mem,update_self,update_of_ne]

variable {b : Num V → Axis H} (L : Listed H b) (P : Enumeration.Projections V)

include L P in
theorem flatten (A : Raw (Tests V)) (lt : ∀ i, b i < a H) :
    ∃ f, Graph.OnDomain V f H.omega ∧
      (∀ i y, Graph.Entry V f i y → Mem V y H.height) ∧
      ∀ z : Axis H, (∃ i : Num V, Graph.Entry V f i.val z.val) ↔ ∃ j, z < b j := by
  obtain ⟨f,hf⟩ := flat_graph H P L.graph
  choose g sur pick using L.spec
  have nums (i : Num V) := (H.numbers _).mp i.property
  have spec (x : Num V) (y : U) : Graph.Entry V f x.val y ↔
      Graph.Entry V (g (A.left x)).val (A.right x).val y := by
    constructor
    · rintro ⟨z,m,t⟩
      obtain ⟨_,u,_,v,_,p,i,hi,j,hj,c,hc,l,r,k,w⟩ := (hf z).mp m
      obtain ⟨rfl,rfl⟩ := t.injective p
      let a : Num V := ⟨i,(H.numbers _).mpr hi⟩
      let d : Num V := ⟨j,(H.numbers _).mpr hj⟩
      have e := (A.fst_graph x a).mp ((P.left x a).mp l)
      have e' := (A.snd_graph x d).mp ((P.right x d).mp r)
      have cc : (⟨c,(H.old _).mpr hc⟩ : Old V) = g a := (pick a _).mp k
      rw [← e,← e',← cc]
      exact w
    · intro m
      have h : Mem V y H.height :=
        H.height_ord.1 _ (lt _) _ ((sur _).range m)
      refine (pair_mem H _ _ _).mp ((hf _).mpr ⟨pair_old H _ _ h,
        x.val,nums _,y,h,(base H).pair_spec _ _,(A.left x).val,nums _,
        (A.right x).val,nums _,(g (A.left x)).val,(H.old _).mp (g _).property,
        (P.left x _).mpr ((A.fst_graph _ _).mpr rfl),
        (P.right x _).mpr ((A.snd_graph _ _).mpr rfl),(pick _ _).mpr rfl,m⟩)
  have clean : Graph.Clean V f H.omega := by
    intro z m
    obtain ⟨_,x,hx,y,_,e,_⟩ := (hf z).mp m
    exact ⟨x,y,hx,e⟩
  refine ⟨f,⟨clean,?_⟩,?_,?_⟩
  · intro x hx
    let i : Num V := ⟨x,(H.numbers _).mpr hx⟩
    obtain ⟨y,v,u⟩ := (sur (A.left i)).1.2 _ (nums (A.right i))
    exact ⟨y,(spec i _).mpr v,fun z d => u z ((spec i z).mp d)⟩
  · rintro i y ⟨z,m,p⟩
    obtain ⟨_,x,_,v,hv,e,_⟩ := (hf z).mp m
    obtain ⟨rfl,rfl⟩ := p.injective e
    exact hv
  · intro z
    constructor
    · rintro ⟨i,p⟩
      exact ⟨A.left i,(sur _).range ((spec i _).mp p)⟩
    · rintro ⟨i,h⟩
      obtain ⟨j,e⟩ := ((sur i).2 _).mp h
      let u : Num V := ⟨j,(H.numbers _).mpr ((sur i).1.domain e)⟩
      refine ⟨A.pair i u,(spec _ _).mpr ?_⟩
      rw [A.left_pair,A.right_pair]
      exact e

end Flatten

/-- No term graph is needed. Each step closes all demands whose fixed
values occur strictly below the current bound. Negative demands need
only their left endpoint as the key support is automatically bounded. -/
structure Step {N X : Type} [LinearOrder N] [LinearOrder X]
    (S : InternalHull.Syntax N X k r) (R : InternalHull.Rel k r X)
    (a u v : X) : Prop where
  positive : ∀ {n} {d : InternalHull.Diagram k r n} {f},
    S.diagrams n d → Holds S R d f a →
    ∃ g, Low g v ∧ InternalHull.Positive S R a d (mask u f) g
  negative : ∀ {p : Profile k r X} {x}, x < u → PTO.Fits (ofLex p).2 x → ¬ InternalHull.Request S R p x a →
    ∃ m : N, ∃ D : InternalHull.Diagram k r m, ∃ f, Low f v ∧ Failed S R a p x D f

structure Chain (H : HeadData V)
    (d : letI := numOrder H; ∀ n : Num V, InternalHull.Diagram k r n → Prop)
    (R : InternalHull.Rel k r (Axis H)) (z : Axis H) where
  bound : Num V → Axis H
  listed : Listed H bound
  lt : ∀ i, bound i < a H
  start : ∃ i, z < bound i
  step : letI := numOrder H
         ∀ i, ∃ j, Step (TupleCode.language H d) R (a H) (bound i) (bound j)

variable {d : letI := numOrder H; ∀ n : Num V, InternalHull.Diagram k r n → Prop}
    {R : InternalHull.Rel k r (Axis H)} {z : Axis H}

/-- Boundedness of the entire part of a tuple below the cut follows
from the maximum lemma, even without monotonicity of the bounds. -/
theorem uniform (b : Num V → Axis H) (l : δ < a H)
    (eq : ∀ x, x < δ ↔ ∃ i, x < b i) :
    letI := numOrder H
    ∀ {n : Num V} {f : Tuple n (Axis H)}, TupleCode.Coded H n f →
      ∃ i, ∀ j, f j < δ → f j < b i := by
  letI := numOrder H
  intro n f c
  by_cases h : ∃ j, f j < δ
  · obtain ⟨u,hu,w⟩ := peak l c h
    obtain ⟨i,m⟩ := (eq _).mp hu
    exact ⟨i,fun j hj => (w j hj).trans_lt m⟩
  · exact ⟨(BareNumbers.numbers H).zero,fun j hj => (h ⟨j,hj⟩).elim⟩

theorem closed_of_steps (b : Num V → Axis H) (l : δ < a H)
    (eq : ∀ x, x < δ ↔ ∃ i, x < b i)
    (st : letI := numOrder H
          ∀ i, ∃ j, Step (TupleCode.language H d) R (a H) (b i) (b j)) :
    letI := numOrder H
    InternalHull.Closed (TupleCode.language H d) R (a H) δ := by
  letI := numOrder H
  refine ⟨l,?_,?_⟩
  · intro n D f ok h
    obtain ⟨i,u⟩ := uniform b l eq h.code
    obtain ⟨j,s⟩ := st i
    obtain ⟨g,low,q,w⟩ := s.positive ok h
    refine ⟨g,fun m => (eq _).mpr ⟨j,low m⟩,q,?_⟩
    intro m y e
    unfold mask at e
    split at e
    · rename_i t
      exact w m y ((if_pos (u m t)).trans e)
    · contradiction
  · intro p x lx fit no
    obtain ⟨i,hi⟩ := (eq _).mp lx
    obtain ⟨j,s⟩ := st i
    obtain ⟨m,D,f,low,t⟩ := s.negative hi fit no
    exact ⟨m,D,f,fun u => (eq _).mpr ⟨j,low u⟩,t⟩

theorem Chain.cut (L : Chain H d R z) (A : Raw (Tests V)) (P : Enumeration.Projections V)
    (no : ¬ ∃ f, Graph.Surj V f H.omega H.height) :
    letI := numOrder H
    ∃ δ, z < δ ∧ InternalHull.Closed (TupleCode.language H d) R (a H) δ := by
  letI := numOrder H
  obtain ⟨f,dom,small,hit⟩ := flatten L.listed P A L.lt
  have eq (x : Axis H) : (∃ i, (chart H).range f i x) ↔ ∃ j, x < L.bound j := by
    rw [← hit]
    exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,small _ _ e,e⟩⟩
  have gap : (missed (a H) ((chart H).range f)).Nonempty := by
    by_contra none
    apply no
    refine ⟨f,dom,fun y => ⟨?_,fun ⟨i,e⟩ => small i y e⟩⟩
    intro h
    obtain ⟨x,l,rfl⟩ := ((chart H).old y).mp h
    by_contra v
    exact none ⟨x,l,fun ⟨i,_,e⟩ => v ⟨_,e⟩⟩
  obtain ⟨δ,⟨l,miss⟩,min⟩ := (chart H).minimum ((chart H).missing f) gap
  have cut (x) : x < δ ↔ ∃ j, x < L.bound j := by
    constructor
    · intro t
      by_contra n
      exact t.not_ge (min (show x ∈ missed (a H) ((chart H).range f) from
        ⟨t.trans l,mt (eq x).mp n⟩))
    · rintro ⟨j,p⟩
      exact lt_of_not_ge fun g => miss ((eq _).mpr ⟨j,g.trans_lt p⟩)
  exact ⟨δ,(cut _).mpr L.start,closed_of_steps L.bound l cut L.step⟩

section Assemble
variable {T : Fin r → U}

theorem initial (P : Enumeration.Projections V) (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    (rep : RowMatrix.Represents H A T R)
    (rows : letI := numOrder H; InternalHull.Rows (TupleCode.language H d) R (a H))
    (chains : ∀ z, z < a H → Nonempty (Chain H d R z)) (lt : z < a H) :
    ∃ u b, z < u ∧ u < b ∧ b < a H ∧
      ∀ i : Fin r, R (InternalHull.Price i (PTO.high k (Axis H))) u b := by
  letI := numOrder H
  obtain ⟨L⟩ := chains z lt
  obtain ⟨u,zu,hu⟩ := L.cut A P no
  obtain ⟨K⟩ := chains u hu.lt
  obtain ⟨b,ub,hb⟩ := K.cut A P no
  have fu := firstDiff rows hu.lt (RowMatrix.fields rep rows _ hu.lt)
  have fb := firstDiff rows hb.lt (RowMatrix.fields rep rows _ hb.lt)
  exact ⟨u,b,zu,ub,hb.lt,fun i => (hb.agreement rows fb _ _ ub).mpr
    (hu.initial rows fu (InternalHull.Price i (PTO.high k (Axis H))) (high_fits _))⟩

end Assemble

theorem codes
    (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V)) (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    {d : letI := numOrder H; ∀ n : Num V, InternalHull.Diagram k (r+1) n → Prop}
    {T : Fin (r+1) → U} {R : InternalHull.Rel k (r+1) (Axis H)}
    (rep : RowMatrix.Represents H A T R)
    (rows : letI := numOrder H; InternalHull.Rows (TupleCode.language H d) R (a H))
    (chains : ∀ z, z < a H → Nonempty (Chain H d R z))
    (sep : letI := numOrder H
           ∀ n (f : Tuple n (Axis H)), TupleCode.Coded H n f → StrictMono f →
             ∀ b, b < a H → Low f b → ∀ p : Profile k (r+1) (Axis H), d n (table R b p f)) :
    Reduct.Codes V k r := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨P⟩ := EdgeCode.projections F A h.zero h.succ law mix
  obtain ⟨u,E,gu,uE,hi,init⟩ := initial P no rep rows chains (gamma_lt H)
  obtain ⟨g,e,l,list,hl,dec⟩ := Enumeration.indexed F P hc (gu.trans uE) hi
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  have ar := TupleCode.arrays F h law mix hi list d R (RowMatrix.bounded F h D rep hi list)
    (fun n f code mono b le => sep n f code mono b (le.trans_lt hi))
  obtain ⟨t,ht,m,q,eq⟩ := Rows.readback P h dec ar
  have a : ∀ Q, Reals V Q → {z | ∃ i, ¬Q i ∧ q.lab i = z} ∈ (chart H).sep.sets := by
    unfold Reading.lab
    rw [eq]
    exact (chart H).failed hi e g.val list
  exact ⟨l,t,hl,ht,fun σ => (m.real_body σ).mpr (q.laws rows hi uE init),
    q.induct hi (Reals V) a⟩

end OmegaY.PTO.Gap.Thin.HullClosure
