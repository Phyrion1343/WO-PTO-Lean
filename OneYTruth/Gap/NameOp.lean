import OneYTruth.Gap.NamePoints

/-!
# An existence criterion for the addition and multiplication charts

The address assignment need only be total on the legal points and
strictly increasing there. Its range is externally bounded by one
outer digit, which can be nonstandard.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}
  {a b c d e f g i j l o p r s t v w x y z : W} {mul : Bool}

structure Score (C : Coding H T) (k : ℕ) (mul : Bool) (a b : W) where
  tag : W → W → Index H k → Prop
  limit : Num V
  total : ∀ i j, Thin.Index.Point T mul a b i j → ∃ u,
    cast H (ofLex u).1 < cast H limit ∧ tag i j u
  strict : ∀ {i j p q u v}, Thin.Index.Point T mul a b i j →
    Thin.Index.Point T mul a b p q → Thin.Index.Before T i j p q →
    tag i j u → tag p q v → u < v
  query : ∀ {X : Type} {Γ : Set (X → U)} {i j : X → W} {v : X → Index H k},
    C.Computed Γ i → C.Computed Γ j → Input H Γ v →
    Def V Γ (fun x => tag (i x) (j x) (v x))

theorem Score.rating (D : Score C k mul a b) (h : Draws T w (Thin.Index.Point T mul a b))
    (e : PairLex.Edges T w r) : Nonempty (Rating C k w r) := by
  letI := numOrder H
  let tag := fun x u => ∃ i j, Graph.Pair T x i j ∧ D.tag i j u
  refine ⟨⟨tag,toLex (D.limit,toLex fun _ => zero H),?_,?_,?_⟩⟩
  · intro x m
    obtain ⟨i,j,d,p⟩ := (h _).mp m
    obtain ⟨u,l,k⟩ := D.total i j p
    exact ⟨u,Prod.Lex.lt_iff.mpr (.inl l),i,j,d,k⟩
  · rintro x y u v m n l ⟨i,j,p,a⟩ ⟨t,s,q,b⟩
    obtain ⟨i',j',p',r⟩ := (h _).mp m
    obtain ⟨t',s',q',z⟩ := (h _).mp n
    obtain ⟨rfl,rfl⟩ := p.injective p'
    obtain ⟨rfl,rfl⟩ := q.injective q'
    exact D.strict r z ((PairLex.lt p q).mp ((e _ _).mp l).2.2) a b
  intro X Γ x v m l
  let old := fun x : Old V => x.val
  let i := (Coding.Computed.new C Γ).fst old
  let j := Coding.Computed.new C (up Γ old)
  refine Coding.Computed.ex (C := C)
    (P := fun z i => ∃ j, Graph.Pair T (x z) i j ∧ D.tag i j (v z)) ?_
  exact Coding.Computed.ex (C := C) (P := fun (z : X × Old V) j =>
    Graph.Pair T (x z.1) (C.read z.2) j ∧ D.tag (C.read z.2) j (v z.1))
      ((((m.fst old).fst old).pair i j).and (D.query i j ((l.fst old).fst old)))

end OmegaY.PTO.Gap.Thin.HeadClock
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b c : S.Obj}
include M

theorem operation (q : Query S C) {mul : Bool} (oa : Head.Ord P a) (ob : Head.Ord P b)
    (D : Score C k mul a b) : ∃ c, Thin.Index.Op P mul a b c := by
  obtain ⟨s,t,p⟩ := point_bounds M.head mul a b
  obtain ⟨w,h⟩ := M.plot (point_small M.head) p
  obtain ⟨r,e⟩ := M.edges w
  obtain ⟨R⟩ := D.rating h e
  obtain ⟨g,c,d,u,v⟩ := M.ranked q R
  have z : Ranking P w r g c := ⟨d,u,v,e,point_pairs oa ob h⟩
  exact ⟨c,oa,ob,z.ord,z.iso M.head h⟩

theorem successor (o : Head.Ord P a) : ∃ s, Check.Succ P a s := by
  obtain ⟨i,rfl⟩ := (M.ordinal_iff _).mp o
  exact ⟨_,next_succ M.idx M.below _⟩

theorem numbers (x : S.Obj) (h : Mem P x M.head.omega) :
    ∃ n, (M.nat n).val = x := by
  rw [← M.omega,M.below] at h
  obtain ⟨i,m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := (low_iff H _).mp m
  exact ⟨n,rfl⟩

theorem nat_strict {i j : Num V} :
    Mem P (M.nat i).val (M.nat j).val ↔ cast H i < cast H j := by
  change Mem P (M.idx _) (M.idx _) ↔ _
  rw [M.idx_mem]
  exact (base_lt H k).lt_iff_lt

theorem natural {i j : Num V} : (M.nat i).val = (M.nat j).val ↔ i = j := by
  letI := numOrder H
  change M.idx _ = M.idx _ ↔ _
  rw [M.idx.injective.eq_iff]
  exact (base_lt H k).injective.eq_iff.trans (cast_strict H).injective.eq_iff

theorem same_depth (q : Query S C) {R : S.Obj → S.Obj → Prop} (d : C.Binary R)
    (oa : Head.Ord P a) (ob : Head.Ord P b)
    (total : ∀ x, Mem P x a → ∃ y, Mem P y b ∧ R x y)
    (inc : ∀ x y, Mem P x y → Mem P y a → ∀ u v, R x u → R y v → Mem P u v) :
    PacketTower.Below P a b := by
  let good := fun i => Mem P i a → ∀ y, Mem P y b → R i y → PacketTower.Below P i y
  have h : C.Unary good := by
    refine Coding.Unary.old ?_
    intro X Γ f t
    let old := fun x : Old V => x.val
    have n := Coding.Computed.new C Γ
    refine (t.mem (.const C a)).imp (Coding.Computed.all (C := C)
      (P := fun x y => Mem P y b → R (f x) y → PacketTower.Below P (f x) y)
      ((n.mem (.const C b)).imp ((d (t.fst old) n).imp ?_)))
    have m := Coding.Computed.new C (up Γ old)
    exact Coding.Computed.all (C := C)
      (P := fun (z : X × Old V) u => Mem P u (f z.1) → Mem P u (C.read z.2))
      ((m.mem ((t.fst old).fst old)).imp (m.mem (n.fst old)))
  have step (i : S.Obj) (ih : ∀ j, Mem P j i → good j) : good i := by
    intro m y p r x l
    obtain ⟨v,u,s⟩ := total x (oa.1 _ m _ l)
    exact (ih x l (oa.1 _ m _ l) _ u s).down M.head (PairLex.member_ord ob u)
      (oa.2 x (oa.1 _ m _ l)) (PairLex.member_ord ob p) (inc _ _ l m _ _ s r)
  intro x m
  obtain ⟨y,p,t⟩ := total _ m
  exact (M.induction q h step _ m y p t).down M.head (PairLex.member_ord ob p)
    (oa.2 _ m) ob p

#print axioms operation
#print axioms same_depth
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
