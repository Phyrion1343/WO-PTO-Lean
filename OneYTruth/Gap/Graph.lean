import OneYTruth.Gap.Transfer
import OneYTruth.Gap.NoEnum

/-!
# Function graphs in the object language of the thin presentation

Every formula is first order in the library's sense. The three arguments
of a graph predicate can have arbitrary variable indices, even repeated
ones. Each macro chooses its own binders strictly above its parameters.
The formulas use only membership and equality apart from the unary
markers for the named objects ω and a.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Function
open Reduct (Mem)

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {ρ : ℕ → U} {η : ℕ → U → Prop}

namespace Graph

def either (p q : Formula) : Formula := .imp (.neg p) q
def both (p q : Formula) : Formula := .and (.imp p q) (.imp q p)

theorem either_real (p q : Formula) :
    (either p q).Real V D ρ η ↔ p.Real V D ρ η ∨ q.Real V D ρ η := by
  rw [either,real_imp,Real]
  exact ⟨fun h => or_iff_not_imp_left.mpr h, fun h => or_iff_not_imp_left.mp h⟩

theorem both_real (p q : Formula) :
    (both p q).Real V D ρ η ↔ (p.Real V D ρ η ↔ q.Real V D ρ η) := by
  rw [both,Real,real_imp,real_imp]
  exact iff_iff_implies_and_implies.symm

def double (z x y : ℕ) : Formula :=
  let t := z+x+y+1
  .all t (both (.rel 0 t z) (either (.eq t x) (.eq t y)))

/-- z = {{x},{x,y}}. -/
def pair (z x y : ℕ) : Formula :=
  let s := z+x+y+1
  let d := s+1
  .ex s (.ex d (.and (double s x x) (.and (double d x y) (double z s d))))

def entry (f x y : ℕ) : Formula :=
  let z := f+x+y+1
  .ex z (.and (.rel 0 z f) (pair z x y))

def Double (V : ℕ → U → U → Prop) (z x y : U) :=
  ∀ t, Mem V t z ↔ t = x ∨ t = y

def Pair (V : ℕ → U → U → Prop) (z x y : U) :=
  ∃ s d, Double V s x x ∧ Double V d x y ∧ Double V z s d

def Entry (V : ℕ → U → U → Prop) (f x y : U) :=
  ∃ z, Mem V z f ∧ Pair V z x y

theorem double_real (z x y : ℕ) :
    (double z x y).Real V D ρ η ↔ Double V (ρ z) (ρ x) (ρ y) := by
  simp (disch := omega) only [double,real_all,both_real,either_real,Real,Double,Mem,
    update_self,update_of_ne]

theorem pair_real (z x y : ℕ) :
    (pair z x y).Real V D ρ η ↔ Pair V (ρ z) (ρ x) (ρ y) := by
  simp (disch := omega) only [pair,Real,double_real,Pair,update_self,update_of_ne]

theorem entry_real (f x y : ℕ) :
    (entry f x y).Real V D ρ η ↔ Entry V (ρ f) (ρ x) (ρ y) := by
  simp (disch := omega) only [entry,Real,pair_real,Entry,Mem,update_self,update_of_ne]

theorem double_first (z x y : ℕ) : (double z x y).firstOrder := by
  simp [double,either,both,Formula.firstOrder,Formula.imp,Formula.all]

theorem pair_first (z x y : ℕ) : (pair z x y).firstOrder := by
  simp only [pair,Formula.firstOrder,double_first,and_self]

theorem entry_first (f x y : ℕ) : (entry f x y).firstOrder := by
  simp [entry,Formula.firstOrder,pair_first]

/-- Only ordered pairs, with first coordinate in w, belong to f. -/
def clean (f w : ℕ) : Formula :=
  let z := f+w+1
  let x := z+1
  let y := x+1
  .all z (.imp (.rel 0 z f)
    (.ex x (.ex y (.and (.rel 0 x w) (pair z x y)))))

def uniqueAt (f x : ℕ) : Formula :=
  let y := f+x+1
  let z := y+1
  .ex y (.and (entry f x y) (.all z (.imp (entry f x z) (.eq z y))))

def onDomain (f w : ℕ) : Formula :=
  let x := f+w+1
  .and (clean f w) (.all x (.imp (.rel 0 x w) (uniqueAt f x)))

def onto (f a : ℕ) : Formula :=
  let y := f+a+1
  let x := y+1
  .all y (both (.rel 0 y a) (.ex x (entry f x y)))

def selects (f : ℕ) : Formula :=
  let x := f+1
  let y := x+1
  .all x (.all y (.imp (entry f x y) (.rel 0 y x)))

def Clean (V : ℕ → U → U → Prop) (f w : U) :=
  ∀ z, Mem V z f → ∃ x y, Mem V x w ∧ Pair V z x y

def UniqueAt (V : ℕ → U → U → Prop) (f x : U) :=
  ∃ y, Entry V f x y ∧ ∀ z, Entry V f x z → z = y

def OnDomain (V : ℕ → U → U → Prop) (f w : U) :=
  Clean V f w ∧ ∀ x, Mem V x w → UniqueAt V f x

def Onto (V : ℕ → U → U → Prop) (f a : U) :=
  ∀ y, Mem V y a ↔ ∃ x, Entry V f x y

def Selects (V : ℕ → U → U → Prop) (f : U) :=
  ∀ x y, Entry V f x y → Mem V y x

theorem clean_real (f w : ℕ) :
    (clean f w).Real V D ρ η ↔ Clean V (ρ f) (ρ w) := by
  simp (disch := omega) only [clean,real_all,real_imp,Real,pair_real,Clean,Mem,
    update_self,update_of_ne]

theorem uniqueAt_real (f x : ℕ) :
    (uniqueAt f x).Real V D ρ η ↔ UniqueAt V (ρ f) (ρ x) := by
  simp (disch := omega) only [uniqueAt,Real,real_all,real_imp,entry_real,UniqueAt,
    update_self,update_of_ne]

theorem onDomain_real (f w : ℕ) :
    (onDomain f w).Real V D ρ η ↔ OnDomain V (ρ f) (ρ w) := by
  simp (disch := omega) only [onDomain,Real,real_all,real_imp,clean_real,uniqueAt_real,
    OnDomain,Mem,update_self,update_of_ne]

theorem onto_real (f a : ℕ) :
    (onto f a).Real V D ρ η ↔ Onto V (ρ f) (ρ a) := by
  simp (disch := omega) only [onto,real_all,both_real,Real,entry_real,Onto,Mem,
    update_self,update_of_ne]

theorem selects_real (f : ℕ) :
    (selects f).Real V D ρ η ↔ Selects V (ρ f) := by
  simp (disch := omega) only [selects,real_all,real_imp,Real,entry_real,Selects,Mem,
    update_self,update_of_ne]

theorem onDomain_first (f w : ℕ) : (onDomain f w).firstOrder := by
  simp [onDomain,clean,uniqueAt,Formula.firstOrder,Formula.all,Formula.imp,
    pair_first,entry_first]

theorem onto_first (f a : ℕ) : (onto f a).firstOrder := by
  simp [onto,both,Formula.firstOrder,Formula.all,Formula.imp,entry_first]

theorem selects_first (f : ℕ) : (selects f).firstOrder := by
  simp [selects,Formula.firstOrder,Formula.all,Formula.imp,entry_first]

end Graph

def surj (f w a : ℕ) : Formula := .and (Graph.onDomain f w) (Graph.onto f a)

/-- HC, to be evaluated in the head. The empty set is allowed even when
there is no function from ω to it. -/
def hcAx : Formula :=
  .all 0 (.imp (.rel 7 0 0)
    (.all 1 (.imp (.ex 2 (.rel 0 2 1)) (.ex 3 (surj 3 0 1)))))

/-- No enumeration is asserted in the outer universe. -/
def noEnumAx : Formula :=
  .all 0 (.imp (.rel 7 0 0)
    (.all 1 (.imp (.rel 5 1 1) (.neg (.ex 2 (surj 2 0 1))))))

def choiceAx : Formula :=
  .all 0 (.imp (.all 1 (.imp (.rel 0 1 0) (.ex 2 (.rel 0 2 1))))
    (.ex 3 (.and (Graph.onDomain 3 0) (Graph.selects 3))))

theorem surj_first (f w a : ℕ) : (surj f w a).firstOrder :=
  ⟨Graph.onDomain_first _ _,Graph.onto_first _ _⟩

theorem hcAx_first : hcAx.firstOrder := by
  simp [hcAx,Formula.firstOrder,Formula.all,Formula.imp,surj_first]

theorem noEnumAx_first : noEnumAx.firstOrder := by
  simp [noEnumAx,Formula.firstOrder,Formula.all,Formula.imp,surj_first]

theorem choiceAx_first : choiceAx.firstOrder := by
  simp [choiceAx,Formula.firstOrder,Formula.all,Formula.imp,
    Graph.onDomain_first,Graph.selects_first]

namespace Graph

def Surj (V : ℕ → U → U → Prop) (f w a : U) :=
  OnDomain V f w ∧ Onto V f a

def HC (V : ℕ → U → U → Prop) :=
  ∀ w, V 7 w w → ∀ a, (∃ x, Mem V x a) → ∃ f, Surj V f w a

def NoEnum (V : ℕ → U → U → Prop) :=
  ∀ w, V 7 w w → ∀ a, V 5 a a → ¬ ∃ f, Surj V f w a

def Choice (V : ℕ → U → U → Prop) :=
  ∀ a, (∀ x, Mem V x a → ∃ y, Mem V y x) → ∃ f, OnDomain V f a ∧ Selects V f

end Graph

theorem surj_real (f w a : ℕ) :
    (surj f w a).Real V D ρ η ↔ Graph.Surj V (ρ f) (ρ w) (ρ a) :=
  and_congr (Graph.onDomain_real _ _) (Graph.onto_real _ _)

theorem hcAx_real : hcAx.Real V D ρ η ↔ Graph.HC V := by
  simp (disch := decide) only [hcAx,real_all,real_imp,Real,surj_real,Graph.HC,Mem,
    update_self,update_of_ne]

theorem noEnumAx_real : noEnumAx.Real V D ρ η ↔ Graph.NoEnum V := by
  simp (disch := decide) only [noEnumAx,real_all,real_imp,Real,surj_real,Graph.NoEnum,
    update_self,update_of_ne]

theorem choiceAx_real : choiceAx.Real V D ρ η ↔ Graph.Choice V := by
  simp (disch := decide) only [choiceAx,real_all,real_imp,Real,Graph.onDomain_real,
    Graph.selects_real,Graph.Choice,Mem,update_self,update_of_ne]


namespace Graph

/-- Pair decoding needs no global extensionality law. Every member of a
Kuratowski pair contains its first coordinate. -/
theorem Pair.shared {z x y t : U} (p : Pair V z x y) (m : Mem V t z) :
    Mem V x t := by
  obtain ⟨s,d,a,b,c⟩ := p
  rcases (c _).mp m with rfl|rfl
  · exact (a _).mpr (.inl rfl)
  · exact (b _).mpr (.inl rfl)

theorem Pair.fst {z x y a b : U} (p : Pair V z x y) (q : Pair V z a b) : a = x := by
  obtain ⟨s,d,h,_,c⟩ := p
  have ax := (h a).mp (q.shared ((c s).mpr (.inl rfl)))
  exact ax.elim id id

theorem Pair.coords {z x y u : U} (p : Pair V z x y) :
    (∃ t, Mem V t z ∧ Mem V u t) ↔ u = x ∨ u = y := by
  obtain ⟨s,d,a,b,c⟩ := p
  constructor
  · rintro ⟨t,m,h⟩
    rcases (c t).mp m with rfl|rfl
    · exact .inl (((a u).mp h).elim id id)
    · exact (b u).mp h
  · exact fun h => ⟨d,(c d).mpr (.inr rfl),(b u).mpr h⟩

theorem Pair.injective {z x y a b : U} (p : Pair V z x y) (q : Pair V z a b) :
    x = a ∧ y = b := by
  obtain rfl := p.fst q
  refine ⟨rfl,?_⟩
  have l := q.coords.mp (p.coords.mpr (.inr (rfl : y = y)))
  have r := p.coords.mp (q.coords.mpr (.inr (rfl : b = b)))
  rcases l with l|l
  · exact r.elim (fun r => l.trans r.symm) Eq.symm
  · exact l

theorem OnDomain.domain {f w x y : U} (ok : OnDomain V f w) (e : Entry V f x y) :
    Mem V x w := by
  obtain ⟨z,m,p⟩ := e
  obtain ⟨a,b,h,q⟩ := ok.1 z m
  exact (p.fst q) ▸ h

theorem OnDomain.single {f w x y z : U} (ok : OnDomain V f w)
    (e : Entry V f x y) (t : Entry V f x z) : y = z := by
  obtain ⟨v,_,one⟩ := ok.2 x (ok.domain e)
  exact (one y e).trans (one z t).symm

theorem Surj.range {f w a x y : U} (s : Surj V f w a) (e : Entry V f x y) :
    Mem V y a := (s.2 y).mpr ⟨x,e⟩

theorem Surj.asFunction {f w a : U} (s : Surj V f w a) :
    ∃ F : {x // Mem V x w} → {y // Mem V y a},
      Function.Surjective F ∧ ∀ x, Entry V f x.val (F x).val := by
  have value (x : {x // Mem V x w}) : ∃ y : {y // Mem V y a}, Entry V f x.val y.val := by
    obtain ⟨y,e,_⟩ := s.1.2 _ x.property
    exact ⟨⟨y,s.range e⟩,e⟩
  choose F h using value
  refine ⟨F,?_,h⟩
  intro y
  obtain ⟨x,e⟩ := (s.2 _).mp y.property
  exact ⟨⟨x,OnDomain.domain s.1 e⟩,Subtype.ext (OnDomain.single s.1 (h _) e)⟩

/-! ### Reading an outer graph for the argument of §9.3

Numerals and old ordinals are decoded in the background. Neither
decoding family nor the range of an outer function must itself be an
object in that background. -/
namespace Read

open OmegaY.PTO.Gap.NoEnum
variable {N O : Type} [LinearOrder N] [LinearOrder O]
    {H : Head O} {B : Background N O} {w a : U}

structure Names (V : ℕ → U → U → Prop) (N : Type) (H : Head O) (w a : U) where
  num : N → U
  ord : O → U
  numbers : ∀ x, Mem V x w ↔ ∃ i, num i = x
  old : ∀ y, Mem V y a ↔ ∃ z ∈ H.old, ord z = y
  unique : ∀ x ∈ H.old, ∀ y ∈ H.old, ord x = ord y → x = y

variable (R : Names V N H w a)

def Names.value (f : U) : Values N O :=
  fun i z => z ∈ H.old ∧ Entry V f (R.num i) (R.ord z)

omit [LinearOrder N] in
theorem Names.lists {f : U} (s : Surj V f w a) : ListsHead (R.value f) H.old := by
  constructor
  · intro i
    have m := (R.numbers (R.num i)).mpr ⟨i,rfl⟩
    obtain ⟨y,e,_⟩ := s.1.2 _ m
    obtain ⟨z,l,rfl⟩ := (R.old _).mp (s.range e)
    exact ⟨z,l,e⟩
  · rintro i x y ⟨l,e⟩ ⟨r,t⟩
    exact R.unique x l y r (OnDomain.single s.1 e t)
  · intro z
    constructor
    · intro l
      obtain ⟨x,e⟩ := (s.2 _).mp ((R.old _).mpr ⟨z,l,rfl⟩)
      obtain ⟨i,rfl⟩ := (R.numbers _).mp (OnDomain.domain s.1 e)
      exact ⟨i,l,e⟩
    · exact fun ⟨_,h⟩ => h.1

theorem Names.excludes [Nonempty N] [Nonempty O] (branch : Branch B H)
    (sep : ∀ f, Tests.Scheme B (R.value f)) : ¬∃ f, Surj V f w a := by
  rintro ⟨f,s⟩
  have solve := R.lists s
  exact contradiction branch (Tests.separation _ (sep f)) solve.single solve.onto

theorem sentence [Nonempty N] [Nonempty O] (branch : Branch B H)
    (names : ∀ w, V 7 w w → ∀ a, V 5 a a → Names V N H w a)
    (sep : ∀ w hw a ha f, Tests.Scheme B ((names w hw a ha).value f)) :
    noEnumAx.Real V D ρ η :=
  noEnumAx_real.mpr fun w hw a ha => (names w hw a ha).excludes branch (sep w hw a ha)

end Read
end Graph

namespace Graph

/-- Bound names never add free coordinates to a macro. -/
theorem double_free (z x y i : ℕ) (h : (double z x y).free false i) :
    i = z ∨ i = x ∨ i = y := by
  simp only [double,Formula.all,Formula.imp,both,either,free,true_and,
    forall_const] at h
  omega

theorem pair_free (z x y i : ℕ) (h : (pair z x y).free false i) :
    i = z ∨ i = x ∨ i = y := by
  simp only [pair,free,forall_const] at h
  rcases h with ⟨l,m,h|h|h⟩ <;> have := double_free _ _ _ _ h <;> omega

theorem entry_free (f x y i : ℕ) (h : (entry f x y).free false i) :
    i = f ∨ i = x ∨ i = y := by
  simp only [entry,free,true_and,forall_const] at h
  rcases h with ⟨_,h|h⟩
  · omega
  · have := pair_free _ _ _ _ h
    omega

theorem onDomain_free (f w i : ℕ) (h : (onDomain f w).free false i) :
    i = f ∨ i = w := by
  simp only [onDomain,clean,uniqueAt,Formula.all,Formula.imp,free,true_and,forall_const] at h
  rcases h with ⟨_,h|⟨_,_,h|h⟩⟩ | ⟨_,h|⟨_,h|⟨_,h|h⟩⟩⟩
  · omega
  · omega
  · have := pair_free _ _ _ _ h
    omega
  · omega
  · have := entry_free _ _ _ _ h
    omega
  · have := entry_free _ _ _ _ h
    omega
  · omega

theorem onto_free (f a i : ℕ) (h : (onto f a).free false i) :
    i = f ∨ i = a := by
  simp only [onto,both,Formula.all,Formula.imp,free,true_and,forall_const] at h
  rcases h with ⟨_,(h|⟨_,h⟩)|(⟨_,h⟩|h)⟩
  · omega
  · have := entry_free _ _ _ _ h
    omega
  · have := entry_free _ _ _ _ h
    omega
  · omega

theorem selects_free (f i : ℕ) (h : (selects f).free false i) : i = f := by
  simp only [selects,Formula.all,Formula.imp,free,true_and,forall_const] at h
  rcases h with ⟨_,_,h|h⟩
  · have := entry_free _ _ _ _ h
    omega
  · omega

theorem surj_free (f w a i : ℕ) (h : (surj f w a).free false i) :
    i = f ∨ i = w ∨ i = a := by
  rcases h with h|h
  · have := onDomain_free f w i h
    omega
  · have := onto_free f a i h
    omega

theorem hc_closed (i : ℕ) : ¬hcAx.free false i := by
  simp only [hcAx,Formula.imp,Formula.all,free,true_and,forall_const]
  rintro ⟨_,h|⟨_,h|⟨_,p⟩⟩⟩
  · omega
  · omega
  · have := surj_free _ _ _ _ p
    omega

theorem noEnum_closed (i : ℕ) : ¬noEnumAx.free false i := by
  simp only [noEnumAx,Formula.imp,Formula.all,free,true_and,forall_const]
  rintro ⟨_,h|⟨_,h|⟨_,p⟩⟩⟩
  · omega
  · omega
  · have := surj_free _ _ _ _ p
    omega

theorem choice_closed (i : ℕ) : ¬choiceAx.free false i := by
  simp only [choiceAx,Formula.imp,Formula.all,free,true_and,forall_const]
  rintro ⟨_,h|⟨_,h|h⟩⟩
  · omega
  · have := onDomain_free _ _ _ h
    omega
  · have := selects_free _ _ h
    omega

end Graph

#print axioms surj_real
#print axioms hcAx_real
#print axioms choiceAx_real
#print axioms noEnumAx_real
#print axioms Graph.Pair.injective
#print axioms Graph.Surj.asFunction
#print axioms Graph.Read.sentence

end OmegaY.PTO.Gap.Thin
