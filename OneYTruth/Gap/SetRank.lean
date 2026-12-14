import OneYTruth.Gap.HeadKit

/-!
# Internal ranks from minima for internal subsets

A partial rank graph must cover all predecessors at every recorded
point. It need not be coded as a function in advance. Minimal disagreement
forces single-valuedness even across two different partial graphs.
-/
namespace OmegaY.PTO.Gap.Thin.SetRank
open OneY.PairPTO.ACA.Second Reduct Formula Function
open Graph (Entry)
variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}
  {w r f g x y z : U}


def Eqn (V : ℕ → U → U → Prop) (w r f x y : U) :=
  (∀ i, Mem V i w → Entry V r i x → ∃ u, Entry V f i u) ∧
  ∀ u, Mem V u y ↔ ∃ i, Mem V i w ∧ Entry V r i x ∧ Entry V f i u

def Good (V : ℕ → U → U → Prop) (w r f : U) :=
  ∀ x y, Entry V f x y → Mem V x w ∧ Eqn V w r f x y

def Value (V : ℕ → U → U → Prop) (w r x y : U) := ∃ f, Good V w r f ∧ Entry V f x y

def good (f : ℕ) : Formula :=
  .all 8 (.all 9 (.imp (Graph.entry f 8 9) (.and (bel 8 6) (.and
    (.all 10 (.imp (bel 10 6) (.imp (Graph.entry 7 10 8) (.ex 11 (Graph.entry f 10 11)))))
    (.all 11 (iffF (bel 11 9) (bounded 10 6
      (.and (Graph.entry 7 10 8) (Graph.entry f 10 11)))))))))

def value (y : ℕ) := Formula.ex 12 (.and (good 12) (Graph.entry 12 0 y))

theorem good_matrix (f : ℕ) : Matrix false (good f) :=
  Val.all_matrix _ (Val.all_matrix _ (Val.imp_matrix (Pure.entry_matrix _ _ _)
    (.both (.mem _ _) (.both
      (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.imp_matrix (Pure.entry_matrix _ _ _)
        (.exists' _ rfl (Pure.entry_matrix _ _ _)))))
      (Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.bd _ _ (by decide)
        (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))))))

theorem good_real :
    (good 12).Real V D σ ζ ↔ Good V (σ 6) (σ 7) (σ 12) := by
  simp (disch := decide) only [good,Good,Eqn,Real,real_all,real_imp,real_iffF,
    bounded,bel,Mem,Graph.entry_real,update_self,update_of_ne]

theorem value_matrix (y : ℕ) : Matrix false (value y) :=
  .exists' _ rfl (.both (good_matrix _) (Pure.entry_matrix _ _ _))

theorem value_real (y : ℕ) (l : y ≠ 12) :
    (value y).Real V D σ ζ ↔ Value V (σ 6) (σ 7) (σ 0) (σ y) := by
  simp (disch := first | assumption | decide) only [value,Value,Real,good_real,
    Graph.entry_real,update_self,update_of_ne]

theorem value_fresh (j y : ℕ) (a : j < 6) (b : j ≠ 0) (c : j ≠ y) :
    ¬(value y).free false j := by
  have := Pure.entry_slots 12 8 9 j
  have := Pure.entry_slots 7 10 8 j
  have := Pure.entry_slots 12 10 11 j
  have := Pure.entry_slots 12 0 y j
  simp only [value,good,Formula.all,imp,iffF,bounded,bel,free,forall_const]
  grind only

def marked (w r : U) := update (fun _ : ℕ => w) 7 r

/-- The only sets used for minimization are subsets of w in the model. -/
def Min (V : ℕ → U → U → Prop) (w r : U) :=
  ∀ s, (∀ i, Mem V i s → Mem V i w) → (∃ i, Mem V i s) →
    ∃ i, Mem V i s ∧ ∀ j, Mem V j s → ¬Entry V r j i

def conflict := Formula.ex 8 (.ex 9 (.and (value 8) (.and (value 9) (.neg (.eq 8 9)))))

theorem conflict_matrix : Matrix false conflict :=
  .exists' _ rfl (.exists' _ rfl (.both (value_matrix _)
    (.both (value_matrix _) (.neg (.eq _ _)))))

theorem conflict_fresh : ¬ conflict.free false 2 := by
  have := value_fresh 2 8 (by decide) (by decide) (by decide)
  have := value_fresh 2 9 (by decide) (by decide) (by decide)
  simp only [conflict,free,forall_const]
  grind only

variable (M : Head.Model V) (m : Min V w r)

include M m in
theorem unique (l : Value V w r x y) (h : Value V w r x z) : y = z := by
  obtain ⟨s,e⟩ := M.separate conflict conflict_matrix conflict_fresh (marked w r)
    (fun _ _ => False)
  simp (disch := decide) only [marked,conflict,Real,value_real,update_of_ne,update_self] at e
  by_contra n
  obtain ⟨i,b,t⟩ := m s (fun _ q => ((e _).mp q).1)
    ⟨x,(e _).mpr ⟨(l.choose_spec.1 _ _ l.choose_spec.2).1,y,z,l,h,n⟩⟩
  obtain ⟨_,u,v,⟨f,p,a⟩,⟨g,q,c⟩,bad⟩ := (e i).mp b
  obtain ⟨_,df,ef⟩ := p _ _ a
  obtain ⟨_,dg,eg⟩ := q _ _ c
  apply bad
  apply Image.ext M
  intro j
  rw [ef,eg]
  constructor
  · rintro ⟨k,hk,d,l⟩
    obtain ⟨o,ho⟩ := dg k hk d
    have eo : j = o := by
      by_contra ne
      exact t k ((e k).mpr ⟨hk,j,o,⟨f,p,l⟩,⟨g,q,ho⟩,ne⟩) d
    exact ⟨k,hk,d,eo.symm ▸ ho⟩
  · rintro ⟨k,hk,d,l⟩
    obtain ⟨o,ho⟩ := df k hk d
    have eo : j = o := by
      by_contra ne
      exact t k ((e k).mpr ⟨hk,j,o,⟨g,q,l⟩,⟨f,p,ho⟩,ne⟩) d
    exact ⟨k,hk,d,eo.symm ▸ ho⟩

theorem Value.mem (h : Value V w r x y) : Mem V x w :=
  (h.choose_spec.1 _ _ h.choose_spec.2).1

include M m in
theorem Value.predecessors (h : Value V w r x y) :
    ∀ u, Mem V u y ↔ ∃ i, Mem V i w ∧ Entry V r i x ∧ Value V w r i u := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨_,d,e⟩ := a x y b
  intro u
  rw [e]
  constructor
  · rintro ⟨i,l,k,p⟩
    exact ⟨i,l,k,f,a,p⟩
  · rintro ⟨i,l,k,v⟩
    obtain ⟨o,ho⟩ := d i l k
    exact ⟨i,l,k,unique M m ⟨f,a,ho⟩ v ▸ ho⟩

def has := Formula.ex 5 (value 5)

theorem has_matrix : Matrix false has := .exists' _ rfl (value_matrix _)

theorem has_fresh : ¬has.free false 2 := by
  exact fun e => value_fresh 2 5 (by decide) (by decide) (by decide) e.2

include M m in
theorem graph :
    ∃ f, ∀ x y, Entry V f x y ↔ Value V w r x y := by
  obtain ⟨s,e⟩ := M.separate has has_matrix has_fresh (marked w r) (fun _ _ => False)
  simp (disch := decide) only [marked,has,Real,value_real,update_of_ne,update_self] at e
  have fn (x : U) (hx : Mem V x s) : ∃ y, ∀ z, Value V w r x z ↔ z = y := by
    obtain ⟨_,y,l⟩ := (e x).mp hx
    exact ⟨y,fun z => ⟨fun a => unique M m a l,fun h => h.symm ▸ l⟩⟩
  have fresh : ∀ j, (value 5).free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j h
    by_contra! n
    exact value_fresh j 5 n.2.2 n.1 n.2.1 h
  obtain ⟨f,_,d⟩ := Image.graph M _ (value_matrix 5) fresh (marked w r) s (Value V w r)
    (by intro x y; simp (disch := decide) only [marked,value_real,update_of_ne,update_self]) fn
  refine ⟨f,fun x y => (d _ _).trans ?_⟩
  exact ⟨And.right,fun h => ⟨(e _).mpr ⟨h.mem,_,h⟩,h⟩⟩

def prev := Graph.entry 7 0 6

theorem prev_fresh : ¬prev.free false 2 := by
  intro e
  have := Pure.entry_slots 7 0 6 2 e
  omega

include M in
theorem image (f w r x : U) (p : ∀ i, Mem V i w → Entry V r i x → Graph.UniqueAt V f i) :
    ∃ y, ∀ u, Mem V u y ↔ ∃ i, Mem V i w ∧ Entry V r i x ∧ Entry V f i u := by
  let σ := update (marked w r) 6 x
  obtain ⟨s,e⟩ := M.separate prev (Pure.entry_matrix _ _ _) prev_fresh σ (fun _ _ => False)
  simp (disch := decide) only [σ,marked,prev,Graph.entry_real,update_of_ne,update_self] at e
  have fresh (j : ℕ) (a : j = 3 ∨ j = 4) : ¬ (Graph.entry 6 0 1).free false j := by
    intro h
    have := Pure.entry_slots 6 0 1 j h
    omega
  have l := M.replace _ (Pure.entry_matrix 6 0 1) (fresh _ (.inl rfl)) (fresh _ (.inr rfl))
    (update (fun _ => s) 6 f) (fun _ _ => False)
  simp (disch := decide) only [Graph.entry_real,update_of_ne,update_self] at l
  obtain ⟨y,g⟩ := l (fun i h => by
    obtain ⟨a,b⟩ := (e i).mp h
    obtain ⟨u,c,t⟩ := p i a b
    exact ⟨u,fun z => ⟨t z,fun d => d.symm ▸ c⟩⟩)
  exact ⟨y,fun u => by simp only [g,e,and_assoc]⟩

include M m in
theorem total (hx : Mem V x w) : ∃ y, Value V w r x y := by
  obtain ⟨f,e⟩ := graph M m
  obtain ⟨s,d⟩ := M.separate has.neg (.neg has_matrix) has_fresh (marked w r)
    (fun _ _ => False)
  simp (disch := decide) only [has,marked,Real,value_real,update_self,update_of_ne] at d
  by_contra miss
  obtain ⟨i,hi,minimal⟩ := m s (fun _ h => ((d _).mp h).1) ⟨x,(d _).mpr ⟨hx,miss⟩⟩
  obtain ⟨l,no⟩ := (d i).mp hi
  have prevs (k : U) (a : Mem V k w) (b : Entry V r k i) : Graph.UniqueAt V f k := by
    have yes : ∃ u, Value V w r k u := by
      by_contra ne
      exact minimal k ((d _).mpr ⟨a,ne⟩) b
    obtain ⟨u,v⟩ := yes
    exact ⟨u,(e _ _).mpr v,fun z h => unique M m ((e _ _).mp h) v⟩
  obtain ⟨y,hy⟩ := image M f w r i prevs
  obtain ⟨g,b⟩ := NatPlus.extend M f i y
  apply no
  refine ⟨y,g,?_,(b _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro j u entry
  have step (k : U) (a : Mem V k w) (t : Entry V r k j) : Graph.UniqueAt V f k := by
    rcases (b _ _).mp entry with q|⟨rfl,rfl⟩
    · obtain ⟨g',good,atj⟩ := (e _ _).mp q
      obtain ⟨v,hv⟩ := (good _ _ atj).2.1 k a t
      have val : Value V w r k v := ⟨g',good,hv⟩
      exact ⟨v,(e _ _).mpr val,fun z h => unique M m ((e _ _).mp h) val⟩
    · exact prevs _ a t
  have old (k z : U) (a : Mem V k w) (t : Entry V r k j) :
      Entry V g k z ↔ Entry V f k z := by
    rw [b]
    refine or_iff_left ?_
    rintro ⟨rfl,_⟩
    obtain ⟨v,hv,_⟩ := step _ a t
    exact no ⟨v,(e _ _).mp hv⟩
  refine ⟨?_,fun k a t => ?_,fun z => ?_⟩
  · rcases (b _ _).mp entry with q|⟨rfl,rfl⟩
    · exact ((e _ _).mp q).mem
    · exact l
  · obtain ⟨v,hv,_⟩ := step _ a t
    exact ⟨v,(old _ _ a t).mpr hv⟩
  · have swap : (∃ k, Mem V k w ∧ Entry V r k j ∧ Entry V g k z) ↔
        ∃ k, Mem V k w ∧ Entry V r k j ∧ Entry V f k z :=
      exists_congr fun k => and_congr_right fun a => and_congr_right fun t => old k z a t
    rw [swap]
    rcases (b _ _).mp entry with q|⟨rfl,rfl⟩
    · simp only [e]
      exact Value.predecessors M m ((e _ _).mp q) _
    · exact hy _

include M m in
theorem collapse : ∃ f b, (∀ i, Mem V i w → ∃ y, Mem V y b ∧ Entry V f i y) ∧
    ∀ i y, Entry V f i y → ∀ u, Mem V u y ↔
      ∃ j, Mem V j w ∧ Entry V r j i ∧ Entry V f j u := by
  have fn : ∀ i, Mem V i w → ∃ y, ∀ z, Value V w r i z ↔ z = y := by
    intro i h
    obtain ⟨y,t⟩ := total M m h
    exact ⟨y,fun z => ⟨fun l => unique M m l t,fun e => e.symm ▸ t⟩⟩
  have ax := M.replace _ (value_matrix 1) (value_fresh _ _ (by decide) (by decide) (by decide))
    (value_fresh _ _ (by decide) (by decide) (by decide)) (marked w r) (fun _ _ => False)
  simp (disch := decide) only [marked,value_real,update_self,update_of_ne] at ax
  obtain ⟨b,hb⟩ := ax fn
  obtain ⟨f,e⟩ := graph M m
  refine ⟨f,b,?_,?_⟩
  · intro i h
    obtain ⟨y,l⟩ := total M m h
    exact ⟨y,(hb _).mpr ⟨i,h,l⟩,(e _ _).mpr l⟩
  · simp only [e]
    exact fun _ _ q => Value.predecessors M m q

#print axioms unique
#print axioms total
#print axioms collapse

end OmegaY.PTO.Gap.Thin.SetRank
