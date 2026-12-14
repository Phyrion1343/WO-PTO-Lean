import OneYTruth.Gap.HistoryWindow

/-!
# Internal bounded scan for the strict past

The search ranges over an actual transitive set of candidates containing
the cutoff, omega and the syntax certificates. Only the set being searched
and the cutoff are parameters. After restricting the quantifiers to this
set, bounded separation in the ambient model constructs the union of all
certified earlier graphs. The supply hypothesis is needed for totality,
not for forming the union.
-/
namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {p i j g a z : U}

namespace Syntax

private theorem impM {p q : Formula} (a : Matrix false p) (b : Matrix false q) :
    Matrix false (.imp p q) := .neg (.both a (.neg b))

private theorem allM {p : Formula} (x : ℕ) (a : Matrix false p) :
    Matrix false (.all x p) := .neg (.exists' x rfl (.neg a))

private theorem iffM {p q : Formula} (a : Matrix false p) (b : Matrix false q) :
    Matrix false (iffF p q) := .both (impM a b) (impM b a)

private theorem altM {p q : Formula} (a : Matrix false p) (b : Matrix false q) :
    Matrix false (alt p q) := .neg (.both (.neg a) (.neg b))

private theorem transM (x : ℕ) : Matrix false (transSet x) :=
  allM _ (impM (.mem _ _) (allM _ (impM (.mem _ _) (.mem _ _))))

private theorem ordM (x : ℕ) : Matrix false (ordSet x) :=
  .both (transM _) (allM _ (impM (.mem _ _) (transM _)))

private theorem tripleM (z i a v t : ℕ) : Matrix false (triple z i a v t) :=
  .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))

private theorem recordM (i a v t : ℕ) : Matrix false (atRow i a v t) :=
  .exists' _ rfl (.both (.mem _ _) (tripleM _ _ _ _ _))

private theorem throughM (i : ℕ) : Matrix false (through i) :=
  altM (.mem _ _) (.eq _ _)

private theorem vacantM (i : ℕ) : Matrix false (vacant i) :=
  allM _ (.neg (.mem _ _))

private theorem beforeM (j i : ℕ) : Matrix false (before j i) :=
  .both (.mem _ _) (allM _ (impM (.mem _ _) (altM (.mem _ _) (.eq _ _))))

private theorem cleanM : Matrix false clean :=
  allM _ (impM (.mem _ _) (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (.exists' _ rfl (.both (throughM _) (tripleM _ _ _ _ _)))))))

private theorem totalM : Matrix false total :=
  allM _ (impM (throughM _) (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (recordM _ _ _ _)))))

private theorem singleM : Matrix false single :=
  allM _ (allM _ (allM _ (impM (recordM _ _ _ _)
    (.both (.eq _ _) (.both (.eq _ _) (.eq _ _))))))

private theorem limitM : Matrix false limit :=
  impM (.both (.neg (vacantM _)) (.neg (.exists' _ rfl (beforeM _ _))))
    (allM _ (iffM (.mem _ _) (.exists' _ rfl (.both (.mem _ _)
      (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
        (.both (recordM _ _ _ _) (.mem _ _)))))))))

private theorem definesM (C : Checks) : Matrix false (defines C) :=
  allM _ (iffM (.mem _ _) (.both (.mem _ _) (.exists' _ rfl
    (.both (.mem _ _) (.both C.changePure (Pure.entry_matrix _ _ _))))))

private theorem definabilityM (C : Checks) : Matrix false (definability C) :=
  let a : Matrix false (legal C) := .both (.mem _ _) C.paramsPure
  .both (allM _ (impM (.mem _ _) (.exists' _ rfl (.exists' _ rfl
    (.both a (definesM C))))))
    (allM _ (allM _ (impM a (.exists' _ rfl (.both (.mem _ _) (definesM C))))))

private theorem successorM (C : Checks) : Matrix false (successor C) :=
  allM _ (impM (beforeM _ _) (allM _ (allM _ (allM _
    (impM (recordM _ _ _ _) (definabilityM C))))))

private theorem checkM (C : Checks) : Matrix false (checkRow C) :=
  .both (throughM _) (.both singleM (.both C.rowPure
    (.both (impM (vacantM _) (vacantM _)) (.both limitM (successorM C)))))

private theorem rowsM (C : Checks) : Matrix false (rows C) :=
  allM _ (allM _ (allM _ (allM _ (impM (recordM _ _ _ _) (checkM C)))))

theorem history_matrix (C : Checks) : Matrix false (history C) :=
  .both (ordM _) (.both cleanM (.both totalM (.both (rowsM C)
    (.exists' _ rfl (.exists' _ rfl (recordM _ _ _ _))))))

end Syntax

namespace History
open Parse

def scan : Formula :=
  .ex 3 (.and (bel 3 8) (.ex 1 (.and (bel 0 1) (.ex 2 (.ex 0
    (.and (.eq 0 3) (history Truth.checks)))))))

theorem scan_matrix : Matrix false scan :=
  .exists' _ rfl (.both (.mem _ _) (.exists' _ rfl (.both (.mem _ _)
    (.exists' _ rfl (.exists' _ rfl (.both (.eq _ _) (Syntax.history_matrix _)))))))

def Hit (V : ℕ → U → U → Prop) (i z : U) :=
  ∃ j g a, Mem V j i ∧ Mem V z g ∧ Runs V j g a

theorem scan_real (σ : ℕ → U) : EdgeCode.Sat V scan σ ↔ Hit V (σ 8) (σ 0) := by
  simp (disch := decide) only [EdgeCode.Sat,scan,Real,bel,history_real (Truth.checked V),
    update_self,update_of_ne]
  constructor
  · rintro ⟨j,m,g,n,a,y,rfl,r⟩
    exact ⟨_,_,_,m,n,r⟩
  rintro ⟨j,g,a,m,n,r⟩
  exact ⟨_,m,_,n,_,j,rfl,r⟩


/-- Relativization to any set, with the bound at slot 13. -/
theorem form_inner {q : Formula} {σ : ℕ → Inside V p} {τ : ℕ → U}
    (m : Matrix false q) (head : τ 13 = p)
    (vars : ∀ i, τ (HeadTest.slot i) = (σ i).val) :
    EdgeCode.Sat V (HeadTest.form q) τ ↔ EdgeCode.Sat (inner V p) q σ := by
  have step {σ : ℕ → Inside V p} {τ : ℕ → U} (head : τ 13 = p)
      (vars : ∀ i, τ (HeadTest.slot i) = (σ i).val) (i : ℕ) (r : Formula)
      (ih : ∀ {σ : ℕ → Inside V p} {τ : ℕ → U}, τ 13 = p →
        (∀ j, τ (HeadTest.slot j) = (σ j).val) →
        (EdgeCode.Sat V (HeadTest.form r) τ ↔ EdgeCode.Sat (inner V p) r σ)) :
      EdgeCode.Sat V (HeadTest.form (.ex i r)) τ ↔
        EdgeCode.Sat (inner V p) (.ex i r) σ := by
    have ne : 13 ≠ HeadTest.slot i := by unfold HeadTest.slot; split_ifs <;> omega
    have fit (x : Inside V p) (j : ℕ) :
        update τ (HeadTest.slot i) x.val (HeadTest.slot j) = (update σ i x j).val := by
      by_cases e : j = i
      · subst i; simp
      rw [update_of_ne (fun h => e (HeadTest.inj h)),update_of_ne e,vars]
    have go (x : Inside V p) := ih (σ := update σ i x)
      (τ := update τ (HeadTest.slot i) x.val) (by rw [update_of_ne ne,head]) (fit x)
    change (∃ u, Mem V (update τ (HeadTest.slot i) u (HeadTest.slot i))
      (update τ (HeadTest.slot i) u 13) ∧
      EdgeCode.Sat V (HeadTest.form r) (update τ (HeadTest.slot i) u)) ↔ ∃ x : Inside V p, _
    simp only [update_self,update_of_ne ne,head]
    exact ⟨fun ⟨x,n,h⟩ => ⟨⟨x,n⟩,(go ⟨x,n⟩).mp h⟩,
      fun ⟨x,h⟩ => ⟨x.val,x.property,(go x).mpr h⟩⟩
  induction m generalizing σ τ with
  | eq x y => simp only [EdgeCode.Sat,HeadTest.form,Real,vars,Subtype.val_inj]
  | mem x y => simp only [EdgeCode.Sat,bel,HeadTest.form,Real,vars,inner]
  | neg _ ih => exact not_congr (ih head vars)
  | both _ _ ih jh => exact and_congr (ih head vars) (jh head vars)
  | exists' i _ _ ih => exact step head vars i _ ih
  | bd i j _ _ ih =>
    apply step head vars i ((bel i j).and _)
    intro σ τ h v
    refine and_congr (show EdgeCode.Sat V (HeadTest.form (bel i j)) τ ↔
      EdgeCode.Sat (inner V p) (bel i j) σ from ?_) (ih h v)
    simp only [EdgeCode.Sat,bel,HeadTest.form,Real,v,inner]

def Supported (V : ℕ → U → U → Prop) (p i z : U) :=
  ∃ j h x, Mem V j i ∧ Mem V h p ∧ Runs V j h x ∧ Mem V z h

theorem hit_iff (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (s : Inside.Syntax V p) (i z : Inside V p) :
    Hit (inner V p) i z ↔ Supported V p i.val z.val := by
  constructor
  · rintro ⟨j,h,x,m,l,r⟩
    exact ⟨j.val,h.val,x.val,m,h.property,(Inside.history H tr w s _ _ _).mp r,l⟩
  rintro ⟨j,h,x,m,l,r,t⟩
  obtain ⟨v,b,q⟩ := r.2.2.2.2
  let B := Inside.passage H tr w
  obtain ⟨a,d⟩ := (B.record_preimage (g := ⟨h,l⟩) q).2.1
  change a.val = x at d
  subst x
  exact ⟨⟨j,tr _ i.property _ m⟩,⟨h,l⟩,a,m,t,(Inside.history H tr w s _ _ _).mpr r⟩

def env (p i : U) := update (update (fun _ => i) 13 p) 1 p

theorem scan_supported (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (s : Inside.Syntax V p) (mi : Mem V i p) (mz : Mem V z p) :
    EdgeCode.Sat V (HeadTest.form scan) (update (env p i) 0 z) ↔ Supported V p i z := by
  let ρ := update (update (fun _ : ℕ => (⟨i,mi⟩ : Inside V p)) 8 ⟨i,mi⟩) 0 ⟨z,mz⟩
  let τ' := update (update (update (fun _ => i) 13 p) 1 p) 0 z
  have fit : ∀ j, τ' (HeadTest.slot j) = (ρ j).val := by
    intro j
    by_cases l : j = 0
    · subst j; simp [τ',ρ,HeadTest.slot]
    by_cases t : j = 1
    · subst j; simp [τ',ρ,HeadTest.slot]
    simp (disch := omega) only [τ',ρ,HeadTest.slot,if_neg l,if_neg t,update_of_ne]
    by_cases h : j = 8 <;> simp [h]
  have read := form_inner (σ := ρ) (τ := τ') scan_matrix (by simp [τ']) fit
  rw [scan_real] at read
  exact read.trans (hit_iff H tr w s (ρ 8) (ρ 0))


theorem scan_exists (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (s : Inside.Syntax V p) (mi : Mem V i p) : ∃ g, Pool V p i g := by
  obtain ⟨g,h⟩ := separate H _ (HeadTest.small scan) (HeadTest.fresh scan) (env p i)
  refine ⟨g,fun z => (h _).trans ?_⟩
  constructor
  · rintro ⟨m,t⟩
    exact (scan_supported H tr w s mi m).mp t
  intro r
  obtain ⟨j,k,x,n,b,r',d⟩ := r
  exact ⟨tr _ b _ d,(scan_supported H tr w s mi (tr _ b _ d)).mpr ⟨j,k,x,n,b,r',d⟩⟩

theorem past_exists (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (s : Inside.Syntax V p) (mi : Mem V i p) (o : Head.Ord V i)
    (sup : Supply V p i) : ∃ g, Pool V p i g ∧ Past V i g := by
  obtain ⟨g,h⟩ := scan_exists H tr w s mi
  exact ⟨g,h,h.past H o sup⟩

theorem run_exists (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (s : Inside.Syntax V p) (mi : Mem V i p) (o : Head.Ord V i)
    (sup : Supply V p i) (newRow : ∀ g, Pool V p i g → Past V i g →
      ∃ a d t, Fresh V i g a d t) : ∃ k a, Runs V i k a := by
  obtain ⟨g,h,t⟩ := past_exists H tr w s mi o sup
  obtain ⟨x,d,u,f⟩ := newRow g h t
  obtain ⟨k,r⟩ := t.finish H o f
  exact ⟨k,x,r⟩

#print axioms scan_exists
#print axioms run_exists
end History
end OmegaY.PTO.Gap.Thin.Levels
