import OneYTruth.Gap.Truth

/-!
# Applying the set axioms to a coded term evaluation

The missing range and failed induction hypotheses are separated by
explicit bounded matrices. Only the projections of profile differences
still need their particular codes. The numerical enumeration whose
nonexistence is used below must be an actual object of the outer model.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open InternalHull
variable {U X : Type} {V : ℕ → U → U → Prop} [LinearOrder X] {k r : ℕ} {a γ : X}
  {M : HeadData V}

/-- Coordinate chart of the old ordinals. Values outside the strict
cut are never read. -/
structure Chart (M : HeadData V) (a : X) where
  loc : X → U
  old : ∀ y, Mem V y M.height ↔ ∃ z, z < a ∧ loc z = y
  order : ∀ x y, x < a → y < a → (x < y ↔ Mem V (loc x) (loc y))
  lim : ∀ x, x < a → ∃ y, y < a ∧ x < y

namespace Chart
variable (C : Chart M a)
def admits (s : Set X) := ∃ y, ∀ z, z ∈ s ↔ z < a ∧ Mem V (C.loc z) y

theorem inside {x : X} (l : x < a) : Mem V (C.loc x) M.height :=
  (C.old _).mpr ⟨x,l,rfl⟩

theorem minimum {s : Set X} (ok : C.admits s) (ne : s.Nonempty) :
    ∃ y, IsLeast s y := by
  obtain ⟨z,hz⟩ := ne
  obtain ⟨y,hy⟩ := ok
  let σ := update (fun _ : ℕ => M.height) 8 y
  have fresh : ¬(bel 0 8).free false 2 := by simp [bel,free]
  obtain ⟨b,hb⟩ := (real_select fresh).mp
    (M.base _ (.sep (.mem _ _) fresh) σ (fun _ _ => False) (fun _ => trivial))
  simp (disch := decide) only [σ,bel,Real,update_self,update_of_ne] at hb
  have eq (w : X) : w ∈ s → Mem V (C.loc w) b :=
    fun l => (hb _).mpr ⟨C.inside ((hy _).mp l).1,((hy _).mp l).2⟩
  have reg := M.base _ .reg (fun _ => b) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne] at reg
  obtain ⟨u,mu,min⟩ := reg ⟨_,eq z hz⟩
  obtain ⟨w,l,rfl⟩ := (C.old _).mp ((hb _).mp mu).1
  refine ⟨w,(hy _).mpr ⟨l,((hb _).mp mu).2⟩,fun i hi => le_of_not_gt fun t => ?_⟩
  exact min _ ((C.order i w (t.trans l) l).mp t) (eq i hi)

def sep : Separation X a where
  sets := C.admits
  least := fun _ h _ => C.minimum h

def head (C : Chart M a) : NoEnum.Head X where
  old := Set.Iio a
  down := fun _ _ l t => t.trans l
  larger := C.lim

def range (f : U) : NoEnum.Values (Num V) X :=
  fun i z => z < a ∧ Graph.Entry V f i.val (C.loc z)

def enumerations : Set (NoEnum.Values (Num V) X) :=
  {t | ∃ f, Graph.OnDomain V f M.omega ∧
    (∀ i y, Graph.Entry V f i y → Mem V y M.height) ∧ t = C.range f}

theorem noEnum (no : ¬ ∃ f, Graph.Surj V f M.omega M.height) :
    NoEnum.NoEnumeration C.enumerations C.head := by
  rintro ⟨_,⟨f,dom,small,rfl⟩,hit⟩
  apply no
  refine ⟨f,dom,fun y => ⟨fun m => ?_,fun ⟨i,e⟩ => small i y e⟩⟩
  obtain ⟨z,l,rfl⟩ := (C.old _).mp m
  obtain ⟨i,_,e⟩ := (hit.onto z).mp l
  exact ⟨i.val,e⟩

def filter (f : ℕ) : Formula :=
  bounded 9 8 (.and (.neg (bel 9 10)) (Delta.entry f 9 0))

theorem filter_small : Matrix true (filter 11) :=
  .bd 9 8 (by decide) (.both (.neg (.mem _ _))
    (Delta.entry_small (by unfold Delta.Clean; omega : Delta.Clean 11)))

theorem fresh : ¬ (filter 11).free false 2 := by
  simp [filter,bounded,bel,Delta.entry,Delta.dbl,alt,free]

theorem image (f y : U) :
    C.admits {z | z < a ∧ ∃ i : Num V, ¬Mem V i.val y ∧ Graph.Entry V f i.val (C.loc z)} := by
  let σ := update (update (update (fun _ : ℕ => M.height) 8 M.omega) 10 y) 11 f
  obtain ⟨b,hb⟩ := (real_select fresh).mp
    (M.base _ (.sep filter_small fresh) σ (fun _ _ => False) (fun _ => trivial))
  simp (disch := decide) only [filter,σ,bel,bounded,Real,update_self,update_of_ne,
    Delta.entry_real (by unfold Delta.Clean; omega : Delta.Clean 11) (by unfold Delta.Clean; omega : Delta.Clean 9)
      (by unfold Delta.Clean; omega : Delta.Clean 0)] at hb
  refine ⟨b,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨l,i,hi,e⟩
    exact ⟨l,(hb _).mpr ⟨C.inside l,i.val,(M.numbers _).mp i.property,hi,e⟩⟩
  · rintro ⟨l,m⟩
    obtain ⟨_,i,d,hi,e⟩ := (hb _).mp m
    exact ⟨l,⟨i,(M.numbers _).mpr d⟩,hi,e⟩


theorem missing (f : U) : missed a (C.range f) ∈ C.sep.sets := by
  let σ := update (update (update (fun _ : ℕ => M.height) 8 M.omega) 10
    (Classical.choose M.least.1.1)) 11 f
  have emp := (Classical.choose_spec M.least.1.1).2
  have h : ¬ (filter 11).neg.free false 2 := fresh
  obtain ⟨b,hb⟩ := (real_select h).mp
    (M.base _ (.sep (.neg filter_small) h) σ (fun _ _ => False) (fun _ => trivial))
  simp (disch := decide) only [filter,σ,bel,bounded,Real,update_self,update_of_ne,
    Delta.entry_real (by unfold Delta.Clean; omega : Delta.Clean 11)
      (by unfold Delta.Clean; omega : Delta.Clean 9)
      (by unfold Delta.Clean; omega : Delta.Clean 0)] at hb
  refine ⟨b,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨l,absent⟩
    refine ⟨l,(hb _).mpr ⟨C.inside l,?_⟩⟩
    rintro ⟨i,d,_,t⟩
    exact absent ⟨⟨i,(M.numbers _).mpr d⟩,l,t⟩
  · rintro ⟨l,m⟩
    refine ⟨l,?_⟩
    rintro ⟨i,_,t⟩
    exact ((hb _).mp m).2 ⟨i.val,(M.numbers _).mp i.property,emp _,t⟩

theorem failed {E : X} (l : E < a) (label : Num V ≃ Set.Iic E)
    (f : U) (code : ∀ (i : Num V) z, z < a → (Graph.Entry V f i.val (C.loc z) ↔ (label i).val = z))
    (P : Num V → Prop) (ok : Reals V P) :
    {z | ∃ i, ¬P i ∧ (label i).val = z} ∈ C.sep.sets := by
  obtain ⟨y,_,rfl⟩ := ok
  have eq : {z | ∃ i, ¬Reduct.read V y i ∧ (label i).val = z} =
      {z | z < a ∧ ∃ i : Num V, ¬Mem V i.val y ∧ Graph.Entry V f i.val (C.loc z)} := by
    ext z
    constructor
    · rintro ⟨i,n,rfl⟩
      have t := (label i).property.trans_lt l
      exact ⟨t,i,n,(code i _ t).mpr rfl⟩
    · rintro ⟨t,i,n,h⟩
      exact ⟨i,n,(code _ _ t).mp h⟩
  rw [eq]
  exact C.image f y


variable [LinearOrder (Num V)] {S : InternalHull.Syntax (Num V) X k (r+1)}
    {R : InternalHull.Rel k (r+1) X}

structure Searches (C : Chart M a) (S : InternalHull.Syntax (Num V) X k (r+1))
    (R : InternalHull.Rel k (r+1) X) where
  rows : InternalHull.Rows S R a
  search : Search S R a
  build : ∀ z, z < a → ∃ f, Graph.OnDomain V f M.omega ∧
    (∀ i y, Graph.Entry V f i y → Mem V y M.height) ∧ Evaluation search z (C.range f)
  fields : ∀ δ, δ < a → Admits C.sep R δ

def supply (no : ¬ ∃ f, Graph.Surj V f M.omega M.height)
    (A : Searches C S R) : Supply S R a where
  rows := A.rows
  B := C.sep
  head := C.head
  old := fun _ => Iff.rfl
  outer := C.enumerations
  no := C.noEnum no
  search := A.search
  build z l := by
    obtain ⟨f,d,sm,h⟩ := A.build z l
    exact ⟨_,⟨f,d,sm,rfl⟩,h,C.missing f⟩
  fields := A.fields

/-- Require reindexings only above the initial parameter γ. Requiring
an enumeration of *every* old segment by a bijection with ω would
already fail at the singleton. -/
def Displays (C : Chart M a) (S : InternalHull.Syntax (Num V) X k (r+1))
    (R : InternalHull.Rel k (r+1) X) (γ : X) :=
  ∀ E, γ < E → E < a → ∃ l e : U, RealObj V l ∧ RealObj V e ∧
    ∃ D : Sentence.Data (Sentence.language (Tests V) k (r+1) (Reduct.read V l) (Reduct.read V e)),
    ∃ h : Reading S R D E, ∃ f : U, ∀ (i : Num V) z,
      z < a → (Graph.Entry V f i.val (C.loc z) ↔ (h.e i).val = z)

theorem codes (no : ¬ ∃ f, Graph.Surj V f M.omega M.height)
    (A : Searches C S R) (l : γ < a) (d : Displays C S R γ) : Codes V k r := by
  apply (C.supply no A).codes l
  intro E gt lt
  obtain ⟨x,y,hx,hy,D,h,f,eq⟩ := d E gt lt
  exact ⟨x,y,hx,hy,D,h,C.failed lt h.e f eq⟩

end Chart
#print axioms Chart.minimum
#print axioms Chart.noEnum
#print axioms Chart.missing
#print axioms Chart.failed
#print axioms Chart.codes

end OmegaY.PTO.Gap.Thin
