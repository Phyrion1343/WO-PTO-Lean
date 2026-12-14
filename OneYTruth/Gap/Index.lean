import OneYTruth.Gap.Head

/-!
# Internal arithmetic certificates for the grid

A point is a pair (i,j). In a sum the block tag i is zero or one, and
the within-block coordinate j belongs to the corresponding summand.
In x*y the block coordinate belongs to y and j belongs to x. The
certificate is a set of Kuratowski triples ((i,j),r) constituting a
bijection preserving and reflecting the lexicographic order. Only the
exponent of a power is external. All other arguments are object variables.
-/
namespace OmegaY.PTO.Gap.Thin.Index
open OneY.PairPTO.ACA.Second Formula Function
open Reduct (Mem)

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {ρ : ℕ → U} {η : ℕ → U → Prop}

/-- Ordinal and tag tests with fresh local variable names. -/
def transitive (x : ℕ) : Formula :=
  .all (x+1) (.imp (bel (x+1) x)
    (.all (x+2) (.imp (bel (x+2) (x+1)) (bel (x+2) x))))

def ordinal (x : ℕ) : Formula :=
  .and (transitive x) (.all (x+1) (.imp (bel (x+1) x) (transitive (x+1))))

def zero (x : ℕ) : Formula := .all (x+1) (.neg (bel (x+1) x))

def one (x : ℕ) : Formula :=
  .ex (x+1) (.and (zero (x+1)) (Graph.double x (x+1) (x+1)))

def Zero (V : ℕ → U → U → Prop) (x : U) := ∀ y, ¬Mem V y x
def One (V : ℕ → U → U → Prop) (x : U) := ∃ y, Zero V y ∧ Graph.Double V x y y

theorem transitive_real (x : ℕ) :
    (transitive x).Real V D ρ η ↔ Head.Trans V (ρ x) := by
  simp (disch := omega) only [transitive,real_all,real_imp,Real,Head.Trans,bel,Mem,
    update_self,update_of_ne]

theorem ordinal_real (x : ℕ) :
    (ordinal x).Real V D ρ η ↔ Head.Ord V (ρ x) := by
  simp (disch := omega) only [ordinal,Real,real_all,real_imp,transitive_real,Head.Ord,bel,Mem,
    update_self,update_of_ne]

theorem zero_real (x : ℕ) : (zero x).Real V D ρ η ↔ Zero V (ρ x) := by
  simp (disch := omega) only [zero,Zero,real_all,Real,bel,Mem,update_self,update_of_ne]

theorem one_real (x : ℕ) : (one x).Real V D ρ η ↔ One V (ρ x) := by
  simp (disch := omega) only [one,One,Real,zero_real,Graph.double_real,update_self,update_of_ne]

theorem ordinal_first (x : ℕ) : (ordinal x).firstOrder := by
  simp [ordinal,transitive,Formula.all,Formula.imp,firstOrder,bel]

theorem one_first (x : ℕ) : (one x).firstOrder := by
  simp [one,zero,Formula.all,firstOrder,bel,Graph.double_first]

/-- false for sums, true for products. -/
def point (mul : Bool) (x y i j : ℕ) : Formula :=
  if mul then .and (bel i y) (bel j x)
  else alt (.and (zero i) (bel j x)) (.and (one i) (bel j y))

def before (i j t u : ℕ) : Formula :=
  alt (bel i t) (.and (.eq i t) (bel j u))

def triple (p i j r : ℕ) : Formula :=
  let q := p+i+j+r+1
  .ex q (.and (Graph.pair q i j) (Graph.pair p q r))

def row (g i j r : ℕ) : Formula :=
  let p := g+i+j+r+1
  .ex p (.and (bel p g) (triple p i j r))

def Point (V : ℕ → U → U → Prop) (mul : Bool) (x y i j : U) :=
  if mul then Mem V i y ∧ Mem V j x
  else (Zero V i ∧ Mem V j x) ∨ (One V i ∧ Mem V j y)

def Before (V : ℕ → U → U → Prop) (i j t u : U) :=
  Mem V i t ∨ (i = t ∧ Mem V j u)

def Triple (V : ℕ → U → U → Prop) (p i j r : U) :=
  ∃ q, Graph.Pair V q i j ∧ Graph.Pair V p q r

def Row (V : ℕ → U → U → Prop) (g i j r : U) :=
  ∃ p, Mem V p g ∧ Triple V p i j r

theorem point_real (mul : Bool) (x y i j : ℕ) :
    (point mul x y i j).Real V D ρ η ↔ Point V mul (ρ x) (ρ y) (ρ i) (ρ j) := by
  cases mul <;> simp only [point,Point,Bool.false_eq_true,if_false,if_true,real_alt,Real,
    zero_real,one_real,bel,Mem]

theorem before_real (i j t u : ℕ) :
    (before i j t u).Real V D ρ η ↔ Before V (ρ i) (ρ j) (ρ t) (ρ u) := by
  simp only [before,Before,real_alt,Real,bel,Mem]

theorem triple_real (p i j r : ℕ) :
    (triple p i j r).Real V D ρ η ↔ Triple V (ρ p) (ρ i) (ρ j) (ρ r) := by
  simp (disch := omega) only [triple,Triple,Real,Graph.pair_real,update_self,update_of_ne]

theorem row_real (g i j r : ℕ) :
    (row g i j r).Real V D ρ η ↔ Row V (ρ g) (ρ i) (ρ j) (ρ r) := by
  simp (disch := omega) only [row,Row,Real,triple_real,bel,Mem,update_self,update_of_ne]

theorem point_first (mul : Bool) (x y i j : ℕ) : (point mul x y i j).firstOrder := by
  cases mul <;> simp [point,alt,firstOrder,bel,zero,Formula.all,one_first]

theorem triple_first (p i j r : ℕ) : (triple p i j r).firstOrder := by
  simp [triple,firstOrder,Graph.pair_first]

theorem row_first (g i j r : ℕ) : (row g i j r).firstOrder := by
  simp [row,firstOrder,bel,triple_first]


/-- Every member is a row over a legal point, with value below z. -/
def clean (mul : Bool) (x y z g : ℕ) : Formula :=
  let p := x+y+z+g+1
  let i := p+1
  let j := p+2
  let r := p+3
  .all p (.imp (bel p g) (.ex i (.ex j (.ex r
    (.and (point mul x y i j) (.and (bel r z) (triple p i j r)))))))

def total (mul : Bool) (x y g : ℕ) : Formula :=
  let i := x+y+g+1
  let j := i+1
  let r := i+2
  .all i (.all j (.imp (point mul x y i j) (.ex r (row g i j r))))

def onto (z g : ℕ) : Formula :=
  let r := z+g+1
  let i := r+1
  let j := r+2
  .all r (.imp (bel r z) (.ex i (.ex j (row g i j r))))

/-- Equality and strict order both agree in the source and target. -/
def compare (g : ℕ) : Formula :=
  let i := g+1
  let j := g+2
  let r := g+3
  let t := g+4
  let u := g+5
  let s := g+6
  .all i (.all j (.all r (.imp (row g i j r)
    (.all t (.all u (.all s (.imp (row g t u s)
      (.and (iffF (.eq r s) (.and (.eq i t) (.eq j u)))
        (iffF (bel r s) (before i j t u))))))))))

def iso (mul : Bool) (x y z : ℕ) : Formula :=
  let g := x+y+z+1
  .ex g (.and (clean mul x y z g)
    (.and (total mul x y g) (.and (onto z g) (compare g))))

def Clean (V : ℕ → U → U → Prop) (mul : Bool) (x y z g : U) :=
  ∀ p, Mem V p g → ∃ i j r, Point V mul x y i j ∧ Mem V r z ∧ Triple V p i j r

def Total (V : ℕ → U → U → Prop) (mul : Bool) (x y g : U) :=
  ∀ i j, Point V mul x y i j → ∃ r, Row V g i j r

def Onto (V : ℕ → U → U → Prop) (z g : U) :=
  ∀ r, Mem V r z → ∃ i j, Row V g i j r

def Compare (V : ℕ → U → U → Prop) (g : U) :=
  ∀ i j r, Row V g i j r → ∀ t u s, Row V g t u s →
    (r = s ↔ i = t ∧ j = u) ∧ (Mem V r s ↔ Before V i j t u)

def Iso (V : ℕ → U → U → Prop) (mul : Bool) (x y z : U) :=
  ∃ g, Clean V mul x y z g ∧ Total V mul x y g ∧ Onto V z g ∧ Compare V g

theorem clean_real (mul : Bool) (x y z g : ℕ) :
    (clean mul x y z g).Real V D ρ η ↔ Clean V mul (ρ x) (ρ y) (ρ z) (ρ g) := by
  simp (disch := omega) only [clean,Clean,real_all,real_imp,Real,point_real,triple_real,
    bel,Mem,update_self,update_of_ne]

theorem total_real (mul : Bool) (x y g : ℕ) :
    (total mul x y g).Real V D ρ η ↔ Total V mul (ρ x) (ρ y) (ρ g) := by
  simp (disch := omega) only [total,Total,real_all,real_imp,Real,point_real,row_real,
    update_self,update_of_ne]

theorem onto_real (z g : ℕ) :
    (onto z g).Real V D ρ η ↔ Onto V (ρ z) (ρ g) := by
  simp (disch := omega) only [onto,Onto,real_all,real_imp,Real,row_real,bel,Mem,
    update_self,update_of_ne]

set_option maxHeartbeats 600000 in
theorem compare_real (g : ℕ) : (compare g).Real V D ρ η ↔ Compare V (ρ g) := by
  simp (disch := omega) only [compare,Compare,real_all,real_imp,real_iffF,Real,row_real,
    before_real,bel,Mem,update_self,update_of_ne]

theorem iso_real (mul : Bool) (x y z : ℕ) :
    (iso mul x y z).Real V D ρ η ↔ Iso V mul (ρ x) (ρ y) (ρ z) := by
  simp (disch := omega) only [iso,Iso,Real,clean_real,total_real,onto_real,compare_real,
    update_self,update_of_ne]

theorem iso_first (mul : Bool) (x y z : ℕ) : (iso mul x y z).firstOrder := by
  simp [iso,clean,total,onto,compare,firstOrder,Formula.all,Formula.imp,iffF,before,
    bel,alt,row_first,triple_first,point_first]

def op (mul : Bool) (x y z : ℕ) : Formula :=
  .and (ordinal x) (.and (ordinal y) (.and (ordinal z) (iso mul x y z)))

def plus (x y z : ℕ) : Formula := op false x y z
def times (x y z : ℕ) : Formula := op true x y z

def power : ℕ → ℕ → ℕ → Formula
  | 0, x, z => .and (ordinal x) (one z)
  | k+1, x, z =>
    let t := x+z+1
    .ex t (.and (power k x t) (times t x z))

def Op (V : ℕ → U → U → Prop) (mul : Bool) (x y z : U) :=
  Head.Ord V x ∧ Head.Ord V y ∧ Head.Ord V z ∧ Iso V mul x y z

def Plus (V : ℕ → U → U → Prop) (x y z : U) := Op V false x y z
def Times (V : ℕ → U → U → Prop) (x y z : U) := Op V true x y z

def Power (V : ℕ → U → U → Prop) : ℕ → U → U → Prop
  | 0, x, z => Head.Ord V x ∧ One V z
  | k+1, x, z => ∃ t, Power V k x t ∧ Times V t x z

theorem op_first (mul : Bool) (x y z : ℕ) : (op mul x y z).firstOrder :=
  ⟨ordinal_first x,ordinal_first y,ordinal_first z,iso_first mul x y z⟩

theorem plus_first (x y z : ℕ) : (plus x y z).firstOrder := op_first false x y z
theorem times_first (x y z : ℕ) : (times x y z).firstOrder := op_first true x y z

theorem power_first (k x z : ℕ) : (power k x z).firstOrder := by
  induction k generalizing z with
  | zero => exact ⟨ordinal_first x,one_first z⟩
  | succ k ih => exact ⟨ih _,times_first _ _ _⟩

theorem op_real (mul : Bool) (x y z : ℕ) :
    (op mul x y z).Real V D ρ η ↔ Op V mul (ρ x) (ρ y) (ρ z) := by
  simp only [op,Op,Real,ordinal_real,iso_real]

theorem plus_real (x y z : ℕ) :
    (plus x y z).Real V D ρ η ↔ Plus V (ρ x) (ρ y) (ρ z) := op_real false x y z

theorem times_real (x y z : ℕ) :
    (times x y z).Real V D ρ η ↔ Times V (ρ x) (ρ y) (ρ z) := op_real true x y z

theorem power_real (k x z : ℕ) :
    (power k x z).Real V D ρ η ↔ Power V k (ρ x) (ρ z) := by
  induction k generalizing z ρ with
  | zero => exact and_congr (ordinal_real _) (one_real _)
  | succ k ih =>
    rw [power,Power]
    simp (disch := omega) only [Real,ih,times_real,update_self,update_of_ne]


/-! ## Verification of the coded order isomorphism

The domain is defined by the legal pairs, independently of the graph.
A witness for Iso gives an actual relation isomorphism on these domains.
This extraction only uses uniqueness of the Kuratowski coordinates.
-/
theorem Triple.injective {p i j r t u s : U} (a : Triple V p i j r)
    (b : Triple V p t u s) : i = t ∧ j = u ∧ r = s := by
  obtain ⟨q,f,g⟩ := a
  obtain ⟨q',l,m⟩ := b
  obtain ⟨rfl,e⟩ := g.injective m
  exact ⟨(f.injective l).1,(f.injective l).2,e⟩

theorem Clean.typed {mul : Bool} {x y z g i j r : U} (c : Clean V mul x y z g)
    (a : Row V g i j r) : Point V mul x y i j ∧ Mem V r z := by
  obtain ⟨p,h,b⟩ := a
  obtain ⟨t,u,s,v,w,d⟩ := c p h
  obtain ⟨rfl,rfl,rfl⟩ := b.injective d
  exact ⟨v,w⟩

abbrev Source (V : ℕ → U → U → Prop) (mul : Bool) (x y : U) :=
  {p : U × U // Point V mul x y p.1 p.2}

abbrev Target (V : ℕ → U → U → Prop) (z : U) := {r : U // Mem V r z}

def SrcLt (V : ℕ → U → U → Prop) (mul : Bool) (x y : U)
    (p q : Source V mul x y) : Prop := Before V p.val.1 p.val.2 q.val.1 q.val.2

def TgtLt (V : ℕ → U → U → Prop) (z : U) (p q : Target V z) : Prop :=
  Mem V p.val q.val

theorem Iso.pack {mul : Bool} {x y z : U} (e : SrcLt V mul x y ≃r TgtLt V z)
    (g : U) (c : Clean V mul x y z g)
    (represented : ∀ (p : Source V mul x y) (r : U),
      Row V g p.val.1 p.val.2 r ↔ (e p).val = r) : Iso V mul x y z := by
  refine ⟨g,c,?_,?_,?_⟩
  · intro i j a
    let p : Source V mul x y := ⟨(i,j),a⟩
    exact ⟨_,(represented p _).mpr rfl⟩
  · intro r a
    obtain ⟨p,h⟩ := e.surjective ⟨r,a⟩
    exact ⟨_,_,(represented p _).mpr (congrArg Subtype.val h)⟩
  · intro i j r a t u s b
    let p : Source V mul x y := ⟨(i,j),(c.typed a).1⟩
    let q : Source V mul x y := ⟨(t,u),(c.typed b).1⟩
    rw [← (represented p _).mp a,← (represented q _).mp b]
    refine ⟨?_, e.map_rel_iff⟩
    rw [Subtype.val_inj,e.injective.eq_iff,Subtype.ext_iff]
    exact Prod.mk.injEq _ _ _ _ |> Eq.to_iff

theorem Iso.iff_represented {mul : Bool} {x y z : U} :
    Iso V mul x y z ↔
      ∃ (e : SrcLt V mul x y ≃r TgtLt V z) (g : U),
        Clean V mul x y z g ∧ ∀ (p : Source V mul x y) (r : U),
          Row V g p.val.1 p.val.2 r ↔ (e p).val = r := by
  constructor
  · rintro ⟨g,c,d,o,h⟩
    have only (i j r s : U) (a : Row V g i j r) (b : Row V g i j s) : r = s :=
      (h _ _ _ a _ _ _ b).1.mpr ⟨rfl,rfl⟩
    -- Retain the same graph when extracting a function.
    have all (p : Source V mul x y) :
        ∃ r : Target V z, Row V g p.val.1 p.val.2 r.val := by
      obtain ⟨r,a⟩ := d _ _ p.property
      exact ⟨⟨r,(c.typed a).2⟩,a⟩
    choose f r using all
    have inj : Function.Injective f := by
      intro p q l
      obtain ⟨a,b⟩ := (h _ _ _ (r p) _ _ _ (r q)).1.mp (congrArg Subtype.val l)
      exact Subtype.ext (Prod.ext a b)
    have sur : Function.Surjective f := by
      intro s
      obtain ⟨i,j,a⟩ := o _ s.property
      let p : Source V mul x y := ⟨(i,j),(c.typed a).1⟩
      exact ⟨p,Subtype.ext (only _ _ _ _ (r p) a)⟩
    let e : SrcLt V mul x y ≃r TgtLt V z :=
      { toEquiv := Equiv.ofBijective f ⟨inj,sur⟩
        map_rel_iff' := fun {p q} => (h _ _ _ (r p) _ _ _ (r q)).2 }
    exact ⟨e,g,c,fun p s => ⟨fun a => only _ _ _ _ (r p) a,fun l => l ▸ r p⟩⟩
  · rintro ⟨e,g,c,h⟩
    exact Iso.pack e g c h

/-! ## Purity of the membership matrices -/
namespace Pure

private theorem all' {x : ℕ} {p : Formula} (h : Matrix false p) :
    Matrix false (.all x p) := .neg (.exists' _ rfl (.neg h))

private theorem imp' {p q : Formula} (h : Matrix false p) (g : Matrix false q) :
    Matrix false (.imp p q) := .neg (.both h (.neg g))

private theorem iff' {p q : Formula} (h : Matrix false p) (g : Matrix false q) :
    Matrix false (iffF p q) := .both (imp' h g) (imp' g h)

private theorem alt' {p q : Formula} (h : Matrix false p) (g : Matrix false q) :
    Matrix false (alt p q) := .neg (.both (.neg h) (.neg g))

private theorem double (x y z) : Matrix false (Graph.double x y z) :=
  all' (iff' (.mem _ _) (imp' (.neg (.eq _ _)) (.eq _ _)))

private theorem pair (x y z) : Matrix false (Graph.pair x y z) :=
  .exists' _ rfl (.exists' _ rfl
    (.both (double _ _ _) (.both (double _ _ _) (double _ _ _))))

private theorem trans (x) : Matrix false (transitive x) :=
  all' (imp' (.mem _ _) (all' (imp' (.mem _ _) (.mem _ _))))

theorem ordinal_matrix (x) : Matrix false (ordinal x) :=
  .both (trans _) (all' (imp' (.mem _ _) (trans _)))

theorem zero_matrix (x) : Matrix false (zero x) := all' (.neg (.mem _ _))

theorem one_matrix (x) : Matrix false (one x) :=
  .exists' _ rfl (.both (zero_matrix _) (double _ _ _))

theorem point_matrix (mul : Bool) (x y i j) : Matrix false (point mul x y i j) := by
  cases mul with
  | false => exact alt' (.both (zero_matrix _) (.mem _ _)) (.both (one_matrix _) (.mem _ _))
  | true => exact .both (.mem _ _) (.mem _ _)

private theorem triple' (p i j r) : Matrix false (triple p i j r) :=
  .exists' _ rfl (.both (pair _ _ _) (pair _ _ _))

private theorem row' (g i j r) : Matrix false (row g i j r) :=
  .exists' _ rfl (.both (.mem _ _) (triple' _ _ _ _))

private theorem clean' (mul x y z g) : Matrix false (clean mul x y z g) :=
  all' (imp' (.mem _ _) (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (.both (point_matrix _ _ _ _ _) (.both (.mem _ _) (triple' _ _ _ _)))))))

private theorem total' (mul x y g) : Matrix false (total mul x y g) :=
  all' (all' (imp' (point_matrix _ _ _ _ _) (.exists' _ rfl (row' _ _ _ _))))

private theorem onto' (z g) : Matrix false (onto z g) :=
  all' (imp' (.mem _ _) (.exists' _ rfl (.exists' _ rfl (row' _ _ _ _))))

private theorem compare' (g) : Matrix false (compare g) :=
  all' (all' (all' (imp' (row' _ _ _ _)
    (all' (all' (all' (imp' (row' _ _ _ _)
      (.both (iff' (.eq _ _) (.both (.eq _ _) (.eq _ _)))
        (iff' (.mem _ _) (alt' (.mem _ _) (.both (.eq _ _) (.mem _ _))))))))))))

theorem op_matrix (mul x y z) : Matrix false (op mul x y z) :=
  .both (ordinal_matrix _) (.both (ordinal_matrix _) (.both (ordinal_matrix _)
    (.exists' _ rfl (.both (clean' _ _ _ _ _)
      (.both (total' _ _ _ _) (.both (onto' _ _) (compare' _)))))))

end Pure

theorem plus_matrix (x y z) : Matrix false (plus x y z) := Pure.op_matrix false x y z
theorem times_matrix (x y z) : Matrix false (times x y z) := Pure.op_matrix true x y z

theorem power_matrix (k x z) : Matrix false (power k x z) := by
  induction k generalizing z with
  | zero => exact .both (Pure.ordinal_matrix x) (Pure.one_matrix z)
  | succ k ih => exact .exists' _ rfl (.both (ih _) (times_matrix _ _ _))

#print axioms plus_first
#print axioms times_first
#print axioms power_first
#print axioms plus_real
#print axioms times_real
#print axioms power_real
#print axioms Iso.iff_represented

end OmegaY.PTO.Gap.Thin.Index
