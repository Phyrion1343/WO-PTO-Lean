import OneYTruth.OmegaPTO.Minimum

/-! Finite keys are charged to the even layer. Infinity is a conjunction
of two diagonal permissions, and is charged to the odd layer. -/
namespace OmegaY.PTO.Unary
open Keys OneY.PairPTO OneY.RootIndexed Ordinal
variable {X : Type} [LinearOrder X] {r n : Nat}

private theorem listing {A B : Type} [Finite A] (p : A → Prop) (f : A → B) :
    ∃ L : List B, ∀ b, b ∈ L ↔ ∃ a, p a ∧ f a = b := by
  classical
  letI := Fintype.ofFinite (Subtype p)
  refine ⟨Finset.univ.toList.map (fun a : Subtype p => f a.val),fun b => ?_⟩
  simp

theorem complete (W : Pair r ((· < ·) : X → X → Prop)) (f : Fin n → X) (c : Fin n)
    {k : Nat} {q u : X} (s : StrictMono f) (b : ∀ a, f a < u) (ctrl : W.rel k q (f c) u) :
    ∃ g : Fin n → X, StrictMono g ∧ (∀ a, g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ j t a z, W.rel j (f t) (f a) (f z) → W.rel j (g t) (g a) (g z)) ∧
      (∀ j t a, (j < k ∨ (j = k ∧ f t < q)) → W.rel j (f t) (f a) u →
        W.rel j (g t) (g a) (f c)) := by
  obtain ⟨L,e⟩ := listing (fun x : Fin r × Fin n × Fin n × Fin n =>
    W.rel x.1 (f x.2.1) (f x.2.2.1) (f x.2.2.2)) (fun x =>
      (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Atom))
  obtain ⟨N,d⟩ := listing (fun x : Fin r × Fin n × Fin n =>
    (x.1.val < k ∨ (x.1.val = k ∧ f x.2.1 < q)) ∧ W.rel x.1 (f x.2.1) (f x.2.2) u)
      (fun x => (⟨x.1,x.2.1,x.2.2⟩ : TopAtom))
  have idx {j t a y} (h : W.rel j (f t) (f a) y) : t ≤ a := by
    exact s.le_iff_le.mp (le_of_eq_or_lt (W.shape h).2.1)
  let G : Diagram := ⟨n,L,by
    intro x l
    obtain ⟨⟨j,t,a,z⟩,p,rfl⟩ := (e _).mp l
    exact ⟨idx p,s.lt_iff_lt.mp (W.shape p).2.2,z.isLt⟩⟩
  let v (i : Nat) := if l : i < n then f ⟨i,l⟩ else u
  have eq (a : Fin n) : v a = f a := dif_pos a.isLt
  have rep : Representation (· < ·) (fun _ => True) W.rel G v := by
    refine ⟨fun _ _ => trivial,?_,?_⟩
    · intro a z l h
      rw [show v a = _ from eq ⟨a,l.trans h⟩,show v z = _ from eq ⟨z,h⟩]
      exact s l
    · intro x l
      obtain ⟨⟨j,t,a,z⟩,p,rfl⟩ := (e _).mp l
      change W.rel j (v t) (v a) (v z)
      rw [eq,eq,eq]; exact p
  have vn : ∀ x ∈ N, x.Valid n ∧ Admissible (· < ·) k c q v x ∧ x.Holds W.rel v u := by
    intro x l
    obtain ⟨⟨j,t,a⟩,⟨ad,p⟩,rfl⟩ := (d _).mp l
    refine ⟨⟨idx p,a.isLt⟩,?_,?_⟩
    · rcases ad with l | ⟨e,l⟩
      · exact .inl l
      · have tc : t < c := s.lt_iff_lt.mp (l.trans_le (le_of_eq_or_lt (W.shape ctrl).2.1))
        exact .inr ⟨e,tc,(eq t).trans_lt l⟩
    · change W.rel j (v t) (v a) u
      rw [eq,eq]; exact p
  obtain ⟨g,hg,fix,low,ends⟩ := W.reflect G c k q u v N c.isLt rep trivial
    (fun i l => (eq ⟨i,l⟩).trans_lt (b _)) (by rw [eq]; exact ctrl)
    (fun _ l => (vn _ l).1) (fun _ l => (vn _ l).2.1) (fun _ l => (vn _ l).2.2)
  rw [eq c] at low ends
  refine ⟨fun a => g a,fun _ j l => hg.ordered _ _ l j.isLt,fun i => low i i.isLt,
    fun a l => (fix _ l).trans (eq a),?_,?_⟩
  · intro j t a z h
    exact hg.relations ⟨j,t,a,z⟩ ((e _).mpr ⟨(⟨j,(W.shape h).1⟩,t,a,z),h,rfl⟩)
  · intro j t a l h
    exact ends ⟨j,t,a⟩ ((d _).mpr ⟨(⟨j,(W.shape h).1⟩,t,a),⟨l,h⟩,rfl⟩)

variable (W : Pair (2*r) ((· < ·) : X → X → Prop))

def decode (j : Nat) (v : WithTop X) (x y : X) : Prop :=
  match v with
  | ⊤ => W.rel (2*j) x x y ∧ W.rel (2*j+1) x x y
  | (t : X) => W.rel (2*j) t x y

@[simp] theorem decode_coe (j : Nat) (x y t : X) :
    decode W j t x y ↔ W.rel (2*j) t x y := Iff.rfl

@[simp] theorem decode_top (j : Nat) (x y : X) :
    decode W j ⊤ x y ↔ W.rel (2*j) x x y ∧ W.rel (2*j+1) x x y := Iff.rfl

theorem lt_at {q t : Key 1 X} (l : t < q) : t 0 < q 0 := by
  obtain ⟨i,_,e⟩ := l
  rwa [Subsingleton.elim i 0] at e

theorem demote {i : Nat} {v w : WithTop X} {x y : X}
    (h : decode W i v x y) (l : w < v) (f : ∀ z : X, w = ↑z → z ≤ x) :
    decode W i w x y := by
  cases w with
  | top => exact False.elim (not_lt_of_ge le_top l)
  | coe a =>
    cases v with
    | top =>
      rcases (f a rfl).eq_or_lt with rfl|e
      · exact ((decode_top _ _ _ _).mp h).1
      · exact W.weaken e ((decode_top _ _ _ _).mp h).1
    | coe z => exact W.weaken (WithTop.coe_lt_coe.mp l) ((decode_coe _ _ _ _ _).mp h)

def charge (i : Nat) (v : WithTop X) : Nat := if v = ⊤ then 2*i+1 else 2*i
def price (v : WithTop X) (x : X) : X := v.untopD x

theorem paid {i : Nat} {v : WithTop X} {x y : X} (h : decode W i v x y) :
    W.rel (charge i v) (price v x) x y := by
  cases v <;> simp [charge,price] at * <;> tauto

def fromPair : Bands 1 r X where
  R j q x y := decode W j (q 0) x y
  p := W.left
  E := W.right
  lt := W.ordered
  valid := by
    intro i q x y h
    obtain ⟨l,_,xy⟩ := W.shape (paid W h)
    refine ⟨by unfold charge at l; split at l <;> omega,⟨?_,?_⟩,xy⟩
    · intro a z _
      rw [Subsingleton.elim a z]
    · intro a z e
      rw [Subsingleton.elim a 0] at e
      rw [e] at h
      exact le_of_eq_or_lt (W.shape ((decode_coe _ _ _ _ _).mp h)).2.1
  initial := fun i l => (decode_top _ _ _ _).mpr
    ⟨W.initial _ (by omega),W.initial _ (by omega)⟩
  weaken := by
    intro i q t x y h f l
    rcases l.eq_or_lt with rfl|lt
    · exact h
    · exact demote W h (lt_at lt) (f.2 0)
  reflect := by
    intro n f c i q u s b p
    obtain ⟨g,m,l,a,h,e⟩ := complete W f c s b (paid W p)
    refine ⟨g,m,l,a,?_,?_⟩
    · intro j t a z v
      cases b : t 0 with
      | none =>
        simp [eval,b] at v ⊢
        exact ⟨h _ _ _ _ v.1,h _ _ _ _ v.2⟩
      | some y =>
        simp [eval,b] at v ⊢
        exact h _ _ _ _ v
    · intro j t a early v
      have a' : j < i ∨ (j = i ∧ eval t f 0 < q 0) :=
        early.imp_right fun u => ⟨u.1,lt_at u.2⟩
      cases b : t 0 with
      | none =>
        simp [eval,b] at v a' ⊢
        exact ⟨e _ _ _ (.inl (by unfold charge; split <;> omega)) v.1,
               e _ _ _ (.inl (by unfold charge; split <;> omega)) v.2⟩
      | some y =>
        simp [eval,b] at v a' ⊢
        apply e _ _ _ _ v
        cases eq : q 0 with
        | top =>
          simp [charge]
          omega
        | coe z =>
          simp [eq] at a'
          simp [charge,price]
          rcases a' with lt|⟨rfl,lt⟩
          · exact .inl (by omega)
          · exact .inr ⟨rfl,lt⟩

theorem unary_bound (r : Nat) (h : 0 < r) : mu 1 r ≤ kappa (2*r) := by
  let L := @Sparse.lt (2*r)
  letI := IsWellOrder.linearOrder L
  letI : WellFoundedLT (Sparse.Point (2*r)) := ⟨(sparseOrder _).wf⟩
  have pos : 0 < 2*r := by omega
  letI : Countable (Sparse.Point (2*r)) :=
    Function.Injective.countable (Function.LeftInverse.injective
      (show Function.LeftInverse (Sparse.Code.point pos) Sparse.Point.name from Sparse.Code.point_name pos))
  exact (fromPair (Sparse.pair (2*r))).minimal

theorem unary_scale : scale 1 = type OneY.Numeric.GeneratedLt := by
  apply le_antisymm _ (oneY_le 0)
  apply (scale_lub 1).2
  rintro _ ⟨r,rfl⟩
  apply (unary_bound _ (Nat.zero_lt_succ r)).trans
  exact (kappa_bounds _).2.le.trans (rho_lt_alpha _).le

end OmegaY.PTO.Unary

#print axioms OmegaY.PTO.Unary.unary_scale