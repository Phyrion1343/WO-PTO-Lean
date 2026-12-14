import OneYTruth.Gap.HistoryReady

/-!
# Limit-level bounds without external well-foundedness

Only nesting, ordinary comprehension from one stage to the next, and
the union equation at the three indicated limit levels are used to
derive the space assumptions of the local construction. The final
coverage theorem explicitly asks for a first failure of the particular
budget test if there is any failure. It does not assert an induction
principle for arbitrary subclasses of the external index type.
-/
namespace OmegaY.PTO.Gap.Thin.Levels.History
open Reduct
variable {U I : Type} {V : ℕ → U → U → Prop} [LinearOrder I]
  {D : I → U} {n : I → I} {i j k : I} {H : HeadData V}

/-- D and n may be external functions. We only use the concrete level
objects as parameters of internal comprehension. -/
structure Tower (V : ℕ → U → U → Prop) (D : I → U) (n : I → I) : Prop where
  nested : ∀ i j, i ≤ j → ∀ x, Mem V x (D i) → Mem V x (D j)
  step : ∀ i, Step V (D i) (D (n i))

structure OpenAt (V : ℕ → U → U → Prop) (D : I → U) (n : I → I) (i : I) : Prop where
  earlier : ∀ x, Mem V x (D i) → ∃ j, j < i ∧ Mem V x (D j)
  stays : ∀ j, j < i → n j < i

theorem Tower.space (h : Tower V D n) (o : OpenAt V D n i) :
    Truth.Partial.Space V (D i) := by
  intro x y mx my
  obtain ⟨j,l,a⟩ := o.earlier _ mx
  obtain ⟨k,r,b⟩ := o.earlier _ my
  have m : max j k < i := max_lt l r
  exact ⟨D (max j k),_,_,_,h.nested _ _ (le_max_left _ _) _ a,
    h.nested _ _ (le_max_right _ _) _ b,h.step _,h.step _,h.step _,
    h.nested _ _ (o.stays _ (o.stays _ (o.stays _ m))).le⟩

/-- In particular the truth set itself appears at the successor
of any such limit containing the three stated objects. -/
theorem Tower.truth (H : HeadData V) (h : Tower V D n) (o : OpenAt V D n i)
    {a d : U} (w : Mem V H.omega (D i)) (ma : Mem V a (D i)) (md : Mem V d (D i))
    (dom : Val.Domain V a d) :
    ∃ t, Mem V t (D (n i)) ∧ Truth.RowTest V a d t :=
  Truth.placed H (h.step _) (h.space o) w ma md dom

theorem Tower.build (H : HeadData V) (h : Tower V D n)
    (p : OpenAt V D n i) (r : OpenAt V D n j) (b : OpenAt V D n k)
    (l : i < j) (u : j < k)
    {x : U} {L : U → U} (ord : Head.Ord V x) (eq : Equation V L x)
    (w : Mem V H.omega (D i)) (mx : Mem V x (D i)) (ma : Mem V (L x) (D i))
    (old : Earlier V L (D i) x) : ∃ g, Mem V g (D k) ∧ Runs V x g (L x) :=
  History.build H ord eq old ((h.space p).room H) (h.step _) (h.space r) (h.step _)
    w mx ma (h.nested _ _ (r.stays _ l).le) (h.nested _ _ (b.stays _ u).le)
    (((h.space b).room H).closed H)

variable {A : U → Prop} {L : U → U} {p r b : U → I}

/-- A choice of three limit levels per cutoff. The first holds the
parameters and earlier codes, the second is for truth, and the third
is the final bound. -/
structure Plan (H : HeadData V) (D : I → U) (n : I → I) (A : U → Prop)
    (L : U → U) (p r b : U → I) : Prop where
  tower : Tower V D n
  ord : ∀ i, A i → Head.Ord V i
  equation : ∀ i, A i → Equation V L i
  open₁ : ∀ i, A i → OpenAt V D n (p i)
  open₂ : ∀ i, A i → OpenAt V D n (r i)
  open₃ : ∀ i, A i → OpenAt V D n (b i)
  order : ∀ i, A i → p i < r i ∧ r i < b i
  omegaIn : ∀ i, A i → Mem V H.omega (D (p i))
  indexIn : ∀ i, A i → Mem V i (D (p i))
  levelIn : ∀ i, A i → Mem V (L i) (D (p i))
  earlier : ∀ i, A i → ∀ j, Mem V j i → A j ∧ b j ≤ p i

def Present (V : ℕ → U → U → Prop) (D : I → U) (L : U → U) (b : U → I) (i : U) :=
  ∃ g, Mem V g (D (b i)) ∧ Runs V i g (L i)

def FirstMiss (V : ℕ → U → U → Prop) (D : I → U) (A : U → Prop)
    (L : U → U) (b : U → I) :=
  (∃ i, A i ∧ ¬Present V D L b i) →
    ∃ i, A i ∧ ¬Present V D L b i ∧ ∀ j, Mem V j i → A j → Present V D L b j

theorem Plan.step (P : Plan H D n A L p r b) {i : U} (h : A i)
    (prev : ∀ j, Mem V j i → A j → Present V D L b j) : Present V D L b i := by
  obtain ⟨l,u⟩ := P.order i h
  apply P.tower.build H (P.open₁ _ h) (P.open₂ _ h) (P.open₃ _ h) l u
    (P.ord _ h) (P.equation _ h) (P.omegaIn _ h) (P.indexIn _ h) (P.levelIn _ h)
  intro j m
  obtain ⟨a,t⟩ := P.earlier i h j m
  obtain ⟨g,y,q⟩ := prev j m a
  exact ⟨g,P.tower.nested _ _ t _ y,q⟩

theorem Plan.cover (P : Plan H D n A L p r b) (min : FirstMiss V D A L b)
    (i : U) (h : A i) : Present V D L b i := by
  by_contra no
  obtain ⟨x,m,q,prev⟩ := min ⟨i,h,no⟩
  exact q (P.step m prev)

#print axioms Tower.truth
#print axioms Tower.build
#print axioms Plan.cover
end OmegaY.PTO.Gap.Thin.Levels.History
