import OneYTruth.Gap.SetTreeBox

/-!
# The original number and real domains inside the quotient

The graph of the model's strict order is internally well-founded. Its
nodes give all finite ordinals in the constructed copy of omega.
The admitted predicates correspond exactly to subsets of this omega.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

theorem ordered (A : Arithmetic W D) :
    ∃ g : Diagram A, ∀ i j, Link g i j ↔ W lessIndex i j := by
  obtain ⟨r,e⟩ := encode (A := A) (P := W lessIndex)
    (fun _ _ a b => Def.rel A lessIndex a b)
  have h : Edge A r = W lessIndex := funext fun i => funext fun j => propext (e i j)
  exact ⟨⟨r, h.symm ▸ A.nat_induct⟩,e⟩

noncomputable def natGraph (A : Arithmetic W D) := (ordered A).choose
noncomputable def num (A : Arithmetic W D) := node (natGraph A)
noncomputable def omega (A : Arithmetic W D) := (cover (natGraph A)).choose

theorem numbers (A : Arithmetic W D) (z : Obj A) :
    mem z (omega A) ↔ ∃ n, num A n = z := (cover (natGraph A)).choose_spec z

theorem below_num (A : Arithmetic W D) (z : Obj A) (n : N) :
    mem z (num A n) ↔ ∃ i, W lessIndex i n ∧ num A i = z := by
  unfold num natGraph
  rw [mem_node]
  exact exists_congr fun _ => and_congr ((ordered A).choose_spec _ _) Iff.rfl

theorem irrefl (x : Obj A) : ¬mem x x := by
  intro k
  have t : ∃ y, ∀ z, mem z y ↔ z = x := by
    obtain ⟨p,rfl⟩ := points x
    have s := Def.eq A (arg D) (Term.const p.root)
    obtain ⟨y,e⟩ := box p.graph s.close
    refine ⟨y,fun z => (e _).trans ⟨?_,?_⟩⟩
    · rintro ⟨i,h,rfl⟩
      change i = p.root at h
      rw [h]
      rfl
    rintro rfl
    exact ⟨_,rfl,rfl⟩
  obtain ⟨y,e⟩ := t
  obtain ⟨z,hz,m⟩ := regular y ⟨x,(e _).mpr rfl⟩
  obtain rfl := (e _).mp hz
  exact m _ k hz

theorem injective (A : Arithmetic W D) : Injective (num A) := by
  intro i j e
  apply A.linear.trichotomous i j
  · exact fun l => irrefl _ ((below_num A (num A j) j).mpr ⟨i,l,e⟩)
  exact fun l => irrefl _ ((below_num A (num A i) i).mpr ⟨j,l,e.symm⟩)

theorem lt_num (A : Arithmetic W D) (i j : N) :
    mem (num A i) (num A j) ↔ W lessIndex i j := by
  rw [below_num]
  exact ⟨fun ⟨k,l,e⟩ => injective A e ▸ l,fun l => ⟨_,l,rfl⟩⟩

theorem zero (A : Arithmetic W D) (z : Obj A) : ¬mem z (num A A.raw.zero) :=
  fun h => by obtain ⟨i,l,_⟩ := (below_num _ _ _).mp h; exact A.zero _ l

theorem successor (A : Arithmetic W D) (i : N) (z : Obj A) :
    mem z (num A (A.raw.S i)) ↔ mem z (num A i) ∨ z = num A i := by
  constructor
  · intro m
    obtain ⟨j,l,rfl⟩ := (below_num _ _ _).mp m
    by_cases b : W lessIndex j i
    · exact .inl ((lt_num _ _ _).mpr b)
    have e := A.linear.trichotomous i j (fun h => (A.succ i j).mpr h l) b
    exact .inr (congrArg _ e.symm)
  rintro (m|rfl)
  · obtain ⟨j,l,rfl⟩ := (below_num _ _ _).mp m
    exact (lt_num _ _ _).mpr (A.linear.trans _ _ _ l (A.lt_succ i))
  exact (lt_num _ _ _).mpr (A.lt_succ _)

theorem to_real (x : Obj A) : D (fun i => mem (num A i) x) := by
  obtain ⟨p,rfl⟩ := points x
  exact (Def.belong (node_def _ (natGraph A) _ (arg D)) (Visible.const _ p)).close

theorem real (A : Arithmetic W D) {P : N → Prop} (p : D P) :
    ∃ x : Obj A, (∀ z, mem z x → mem z (omega A)) ∧ ∀ i, mem (num A i) x ↔ P i := by
  obtain ⟨x,h⟩ := box (natGraph A) p
  refine ⟨x,fun z m => ?_,fun i => (h _).trans ⟨?_,?_⟩⟩
  · obtain ⟨i,_,rfl⟩ := (h _).mp m
    exact (numbers A _).mpr ⟨i,rfl⟩
  · rintro ⟨j,a,b⟩
    exact injective A b ▸ a
  exact fun t => ⟨_,t,rfl⟩

theorem encodes (A : Arithmetic W D) (P : N → Prop) :
    (∃ x, ∀ i, mem (num A i) x ↔ P i) ↔ D P := by
  constructor
  · rintro ⟨x,h⟩
    rw [← show (fun i => mem (num A i) x) = P from funext fun i => propext (h i)]
    exact to_real _
  intro p
  obtain ⟨x,_,h⟩ := real A p
  exact ⟨x,h⟩

#print axioms encodes
#print axioms successor

end OmegaY.PTO.Gap.SetTree
