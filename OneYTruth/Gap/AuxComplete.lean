import OneYTruth.Gap.AuxFilter

/-! Completeness for the three-sorted tableau. The named model has
one countable domain for each sort. Equalities are still predicates,
and real variables need not be extensionally distinct. -/
namespace OmegaY.PTO.Gap.Aux
open Claim
variable {K r m : ℕ} {T : Theory K r m}

namespace Filter
variable (M : Filter T)

def positive (a : Atom K r m) := M.Has true (Env.capture a) (.atom a)

def term : Named K r m where
  eqN x y := M.positive (.numEq x y)
  test i x y := M.positive (.test i x y)
  mem x X := M.positive (.mem x X)
  eqO x y := M.positive (.same x y)
  lt x y := M.positive (.below x y)
  rel i u a := M.positive (.call i u a)

theorem realize {c : Cond T} (B : Named K r m) (v : Names)
    (h : ∀ d σ a, (⟨d,σ,.atom a⟩ : Claim K r m) ∈ c.ctx →
      Signed d (B.atom (v.subst (Env.read σ)) a))
    {d σ a} (m : (⟨d,σ,.atom a⟩ : Claim K r m) ∈ c.ctx) :
    Signed d ((pull B v).atom Val.ident (a.ground (Env.read σ))) := by
  rw [Atom.realize,Val.id_subst,pulled]
  exact h _ _ _ m

theorem fits (c : Cond T) :
    ∃ B : Named K r m, ∀ d σ a, (⟨d,σ,.atom a⟩ : Claim K r m) ∈ c.ctx →
      Signed d (B.atom Val.ident (a.ground (Env.read σ))) := by
  have sat : ConsistentAtoms c.ctx := Classical.byContradiction fun h => c.ok (.close h)
  obtain ⟨B,v,h⟩ := sat
  exact ⟨pull B v,fun _ _ _ e => realize B v h e⟩

theorem decide_atom (a : Atom K r m) (d : Bool)
    (h : M.Has d (Env.capture a) (.atom a)) : M.positive a ↔ d = true := by
  cases d with
  | true => exact iff_of_true h rfl
  | false =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨c,g,hc⟩
    obtain ⟨e,u,he⟩ := h
    obtain ⟨f,_,l,r⟩ := M.directed c g e u
    obtain ⟨B,hB⟩ := fits f
    exact (neg.mp (hB _ _ _ ((show e.ctx ⊆ f.ctx from r) he)))
      (pos.mp (hB _ _ _ ((show c.ctx ⊆ f.ctx from l) hc)))

theorem primitive {a : Atom K r m} (h : a.primitive) :
    M.term.atom Val.ident a ↔ M.positive a := by
  cases a with
  | legal | past => contradiction
  | bot =>
    refine iff_of_false id ?_
    rintro ⟨c,_,e⟩
    obtain ⟨B,t⟩ := fits c
    exact t _ _ _ e
  | _ => rfl

theorem atom {σ : Env} {a : Atom K r m} {d : Bool} (h : M.Has d σ (.atom a)) :
    Signed d (M.term.atom (Env.read σ) a) := by
  classical
  let z := a.ground (Env.read σ)
  choose b pick using fun u : Atom K r m => M.decide (Env.capture u) (.atom u)
  let ticket := fun u => (⟨b u,Env.capture u,.atom u⟩ : Claim K r m)
  let L := insert (⟨d,σ,.atom a⟩ : Claim K r m) (z.deps.image ticket)
  obtain ⟨c,_,all⟩ := M.together L (by
    intro t m
    rcases Finset.mem_insert.mp m with rfl|g
    · exact h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp g
    exact pick u)
  obtain ⟨B,hB⟩ := fits c
  have e : M.term.atom Val.ident z ↔ B.atom Val.ident z := by
    apply Atom.agree
    intro u hu
    have v := hB _ _ _ (all (ticket u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)))
    rw [Env.captured] at v
    rw [M.primitive (z.deps_primitive u hu),M.decide_atom u _ (pick u)]
    cases k : b u <;> rw [k] at v
    · exact iff_of_false (by decide) v
    · exact iff_of_true rfl v
  have eq : M.term.atom (Env.read σ) a ↔ B.atom Val.ident z :=
    (a.realize M.term Val.ident (Env.read σ)).symm.trans e
  rw [eq]
  exact hB _ _ _ (all _ (Finset.mem_insert_self _ _))

theorem clash {Γ : Context K r m} {σ : Env} {p : F K r m}
    (l : ⟨true,σ,p⟩ ∈ Γ) (r : ⟨false,σ,p⟩ ∈ Γ) : Refute T Γ := by
  induction p generalizing Γ σ with
  | atom a =>
    apply Refute.close
    rintro ⟨B,v,h⟩
    exact (neg.mp (h _ _ _ r)) (pos.mp (h _ _ _ l))
  | imp p q hp hq =>
    apply Refute.deny r
    apply Refute.arrow (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ l))
    · exact hp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    · exact hq List.mem_cons_self (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
  | all s x p ih =>
    obtain ⟨y,f⟩ := fresh s Γ
    apply Refute.witness y r f
    apply Refute.inst y (List.mem_cons_of_mem _ l)
    exact ih List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

theorem opposite {σ : Env} {p : F K r m}
    (h : M.Has true σ p) (j : M.Has false σ p) : False := by
  obtain ⟨c,g,l⟩ := h
  obtain ⟨e,u,r⟩ := j
  obtain ⟨f,_,i,k⟩ := M.directed c g e u
  exact f.ok (clash ((show c.ctx ⊆ f.ctx from i) l) ((show e.ctx ⊆ f.ctx from k) r))

theorem correct (p : F K r m) (σ : Env) (d : Bool) (h : M.Has d σ p) :
    Signed d (M.term.holds (Env.read σ) p) := by
  induction p generalizing σ d with
  | atom a => exact M.atom h
  | imp p q left right =>
    obtain ⟨c,g,i⟩ := M.full (.arrow d σ p q)
    rw [Frame.holds]
    cases d with
    | true =>
      rcases i with i|i|i
      · exact (M.opposite h ⟨c,g,i⟩).elim
      · exact pos.mpr fun t => (neg.mp (left _ false ⟨c,g,i⟩) t).elim
      · exact pos.mpr fun _ => pos.mp (right _ true ⟨c,g,i⟩)
    | false =>
      rcases i with i|⟨i,j⟩
      · exact (M.opposite ⟨c,g,i⟩ h).elim
      · exact neg.mpr fun t => neg.mp (right _ false ⟨c,g,j⟩) (t (pos.mp (left _ true ⟨c,g,i⟩)))
  | all s x p ih =>
    cases d with
    | true =>
      rw [pos,Frame.all_names]
      intro y
      obtain ⟨c,g,i⟩ := M.full (.all true σ s x y p)
      rcases i with i|i
      · exact (M.opposite h ⟨c,g,i⟩).elim
      · rw [← Env.read_put]
        exact ih _ true ⟨c,g,i⟩
    | false =>
      rw [neg,Frame.all_names]
      intro t
      obtain ⟨c,g,i⟩ := M.full (.all false σ s x 0 p)
      rcases i with i|⟨y,i⟩
      · exact M.opposite ⟨c,g,i⟩ h
      · exact neg.mp (ih _ false ⟨c,g,i⟩) (by rw [Env.read_put]; exact t _)

theorem model : Models M.term T := by
  intro p h
  exact (p.valid_finite _).mpr fun σ => pos.mp (M.correct _ _ true (M.axioms σ h))

end Filter

theorem complete {Γ : Context K r m} (h : ∀ B : Named K r m, Models B T →
    ¬ Accepts B Val.ident Γ) : Refute T Γ := by
  by_contra n
  let c : Cond T := ⟨Γ,n⟩
  obtain ⟨M,g⟩ := Filter.start c
  apply h M.term M.model
  intro z m
  exact M.correct _ _ _ ⟨c,g,m⟩

theorem iff_models {Γ : Context K r m} :
    Refute T Γ ↔ ∀ B : Named K r m, Models B T → ∀ v, ¬Accepts B v Γ :=
  ⟨Refute.sound,fun h => complete fun B m => h B m Val.ident⟩

theorem finite_refutation {Γ : Context K r m}
    (h : ∀ B : Named K r m, Models B T → ¬Accepts B Val.ident Γ) :
    ∃ S : Theory K r m, S.Finite ∧ S ⊆ T ∧ Refute S Γ :=
  (complete h).finite

#print axioms Filter.correct
#print axioms complete
#print axioms finite_refutation
end OmegaY.PTO.Gap.Aux
