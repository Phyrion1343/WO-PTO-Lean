import OneYTruth.Gap.SetTreeFiniteRank

/-!
# Definable countable classes in the constructible universe

A partial enumeration by the internal integers can cover a proper
class. Transitivity allows us to turn such an enumeration into a set.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {i j x y z u v d t r c : Obj A}
  {S T : Obj A → Prop} {R : Obj A → Obj A → Prop}

structure Listing (S : Obj A → Prop) where
  read : Obj A → Obj A → Prop
  test : Binary read
  typed : ∀ ⦃i x⦄, read i x → mem i (omega A) ∧ L x
  single : ∀ ⦃i x y⦄, read i x → read i y → x = y
  covers : ∀ x, S x ↔ ∃ i, read i x

def Small (S : Obj A → Prop) := Nonempty (Listing S)

theorem Listing.exact (l : Listing S) {x i} (h : l.read i x) : S x :=
  (l.covers x).mpr ⟨_,h⟩

theorem Small.inside (h : Small S) (m : S x) : L x := by
  obtain ⟨l⟩ := h
  obtain ⟨i,k⟩ := (l.covers _).mp m
  exact (l.typed k).2

theorem Small.definable (h : Small S) : Unary S := by
  obtain ⟨l⟩ := h
  intro X Γ x p
  have d : Def Γ (fun z => ∃ i, mem i (omega A) ∧ l.read i (x z)) :=
    exMem (Term.const (omega_L _)) fun _ m _ t => l.test t (p.comp m)
  exact d.congr fun z => (exists_congr fun _ =>
    and_iff_right_of_imp fun k => (l.typed k).1).trans (l.covers _).symm

theorem Small.pull (h : Small S) : Property S := by
  have t : Property (fun x => L x ∧ S x) := Unary.pull (P := S) h.definable
  intro X Γ x p
  exact (t p).congr fun _ => and_iff_right_of_imp h.inside

theorem Small.congr (h : Small S) (e : ∀ u, S u ↔ T u) : Small T :=
  (show S = T from funext fun u => propext (e u)) ▸ h

theorem Small.singleton (h : L x) : Small (fun u => u = x) := by
  let R (i u) := mem i (omega A) ∧ u = x
  refine ⟨R,fun i u => (Def.mem i (Term.const (omega_L _))).and (Def.eq u (Term.const h)),
    fun {_ _} k => ⟨k.1,k.2.symm ▸ h⟩,fun {_ _ _} a b => a.2.trans b.2.symm,
    fun _ => ⟨fun k => ⟨_,(numbers _ _).mpr ⟨A.raw.zero,rfl⟩,k⟩,fun ⟨_,e⟩ => e.2⟩⟩

theorem Small.nats (A : Arithmetic W D) : Small (fun x => mem x (SetTree.omega A)) := by
  let R (i u) := mem i (SetTree.omega A) ∧ u = i
  refine ⟨R,fun i u => (Def.mem i (Term.const (omega_L _))).and (Def.eq u i),
    fun {_ _} k => ⟨k.1,k.2.symm ▸ (omega_L _).down k.1⟩,
    fun {_ _ _} a b => a.2.trans b.2.symm,fun x => ⟨fun k => ⟨x,k,rfl⟩,?_⟩⟩
  rintro ⟨i,p,rfl⟩
  exact p

theorem Small.sub (h : Small S) (d : Unary T) (s : ∀ x, T x → S x) : Small T := by
  obtain ⟨l⟩ := h
  refine ⟨fun i x => l.read i x ∧ T x,fun i x => (l.test i x).and (d x),
    fun {_ _} e => l.typed e.1,fun {_ _ _} a b => l.single a.1 b.1,fun x => ⟨?_,?_⟩⟩
  · intro k
    obtain ⟨i,u⟩ := (l.covers _).mp (s _ k)
    exact ⟨i,u,k⟩
  exact fun ⟨_,_,k⟩ => k

theorem Small.image (h : Small S) (d : Binary R)
    (one : ∀ x y z, S x → L y → L z → R x y → R x z → y = z) :
    Small (fun y => L y ∧ ∃ x, S x ∧ R x y) := by
  obtain ⟨l⟩ := h
  let B (i y : Obj A) := L y ∧ ∃ x, L x ∧ l.read i x ∧ R x y
  have b : Binary B := by
    intro X Γ i y p q
    refine Def.congr (exL (P := fun z x => l.read (i z) x ∧ R x (y z)) ?_)
      (fun z => (and_iff_right (q.inside z)).symm)
    intro Y Δ π m x t
    exact (l.test (p.comp m) t).and (d t (q.comp m))
  refine ⟨B,b,?_,?_,fun _ => ?_⟩
  · rintro i y ⟨k,x,_,u,_⟩
    exact ⟨(l.typed u).1,k⟩
  · rintro i y z ⟨k,x,_,u,v⟩ ⟨m,w,_,a,b⟩
    obtain rfl := l.single u a
    exact one _ _ _ (l.exact u) k m v b
  constructor
  · rintro ⟨v,x,k,e⟩
    obtain ⟨i,u⟩ := (l.covers _).mp k
    exact ⟨i,v,x,(l.typed u).2,u,e⟩
  rintro ⟨_,v,x,_,u,e⟩
  exact ⟨v,x,l.exact u,e⟩

theorem Small.map (h : Small S) (d : Binary R)
    (one : ∀ x y z, S x → R x y → R x z → y = z)
    (r : ∀ x y, S x → R x y → L y) :
    Small (fun y => ∃ x, S x ∧ R x y) :=
  (h.image d fun x y z p _ _ => one x y z p).congr fun _ =>
    and_iff_right_of_imp fun ⟨_,k,e⟩ => r _ _ k e

theorem Small.collect (h : Small S) (t : ∀ x y, S x → mem y x → S y) :
    ∃ a, L a ∧ ∀ x, mem x a ↔ S x := by
  obtain ⟨l⟩ := h
  obtain ⟨a,k,p⟩ := Relative.collect l.test (omega_L _) (fun _ _ _ m => (l.typed m).2)
    (fun {_ _ _} _ u v => l.single u v) (by
      intro i y z _ m p
      obtain ⟨j,q⟩ := (l.covers z).mp (t _ _ (l.exact m) p)
      exact ⟨_,(l.typed q).1,q⟩)
  exact ⟨a,k,fun z => (p z).trans ((exists_congr fun _ =>
    and_iff_right_of_imp fun m => (l.typed m).1).trans (l.covers _).symm)⟩

theorem Small.surj (h : Small (fun z => mem z x)) (b : L x) (e : ∃ y, mem y x) :
    ∃ f, L f ∧ Graph.Surj (V A) f (SetTree.omega A) x := by
  obtain ⟨l⟩ := h
  obtain ⟨v,k⟩ := e
  let R (i y : Obj A) := mem i (SetTree.omega A) ∧
    (l.read i y ∨ (¬∃ u, mem u x ∧ l.read i u) ∧ y = v)
  have d : Binary R := by
    intro X Γ i y p q
    refine (Def.mem p (Term.const (omega_L _))).and ((l.test p q).or
      (Def.and (Def.neg (exMem (Term.const b) ?_)) (Def.eq q (Term.const (b.down k)))))
    intro Y Δ π m u t
    exact l.test (p.comp m) t
  have bound (i y) (w : R i y) : mem i (SetTree.omega A) ∧ mem y x :=
    ⟨w.1,w.2.elim (fun p => l.exact p) (fun e => e.2.symm ▸ k)⟩
  obtain ⟨f,a,t,u⟩ := Relative.function d (omega_L _) b bound (by
    intro i p
    by_cases w : ∃ y, mem y x ∧ l.read i y
    · obtain ⟨y,_,q⟩ := w
      exact ⟨y,p,.inl q⟩
    exact ⟨v,p,.inr ⟨w,rfl⟩⟩) (by
    rintro i y z ⟨_,p|⟨p,rfl⟩⟩ ⟨_,q|⟨q,rfl⟩⟩
    · exact l.single p q
    · exact (q ⟨_,l.exact p,p⟩).elim
    · exact (p ⟨_,l.exact q,q⟩).elim
    rfl)
  refine ⟨f,a,t,fun y => ⟨fun m => ?_,fun ⟨i,p⟩ => (bound _ _ ((u _ _).mp p)).2⟩⟩
  obtain ⟨i,p⟩ := (l.covers y).mp m
  exact ⟨i,(u _ _).mpr ⟨(l.typed p).1,.inl p⟩⟩

theorem Small.ofSurj (h : L x) (a : L y) (e : Graph.Surj (V A) y (SetTree.omega A) x) :
    Small (fun z => mem z x) := by
  exact ⟨Graph.Entry (V A) y,fun i z => Def.entry (Term.const a) i z,
    fun {_ _} p => ⟨e.1.domain p,h.down ((e.2 _).mpr ⟨_,p⟩)⟩,
    fun {_ _ _} p q => e.1.single p q,e.2⟩


theorem Small.side (h : Small S) (b : Obj A) (k : b = tag₀ A ∨ b = tag₁ A) :
    ∃ l : Listing S, ∀ i x, l.read i x → ∃ j, Triangle.Bit b j i := by
  have m : L b := k.elim (fun e => e.symm ▸ num_L A A.raw.zero)
    (fun e => e.symm ▸ num_L A (A.raw.S A.raw.zero))
  obtain ⟨l⟩ := h
  let R (i x : Obj A) := ∃ j, mem j (omega A) ∧ Triangle.Bit b j i ∧ l.read j x
  have d : Binary R := by
    intro X Γ i x p q
    refine exMem (Term.const (omega_L A)) ?_
    intro Y Δ π w j t
    exact (bit_def m t (p.comp w)).and (l.test t (q.comp w))
  have spec (i x) (h : R i x) : ∃ j, Triangle.Bit b j i := by
    obtain ⟨j,_,a,_⟩ := h
    exact ⟨j,a⟩
  refine ⟨⟨R,d,?_,?_,?_⟩,spec⟩
  · rintro i x ⟨j,h,k,v⟩
    exact ⟨k.finite h,(l.typed v).2⟩
  · rintro i x y ⟨j,_,p,h⟩ ⟨k,_,q,v⟩
    obtain rfl := (p.injective q).2
    exact l.single h v
  intro x
  refine ⟨?_,fun ⟨_,_,_,_,h⟩ => l.exact h⟩
  intro e
  obtain ⟨j,v⟩ := (l.covers _).mp e
  obtain ⟨i,p⟩ := Triangle.bit (member_ord (omega_ord A) (l.typed v).1) k
  exact ⟨_,_,(l.typed v).1,p,v⟩

theorem Small.or (h : Small S) (k : Small T) : Small (fun x => S x ∨ T x) := by
  obtain ⟨l,u⟩ := h.side _ (.inl rfl)
  obtain ⟨r,v⟩ := k.side _ (.inr rfl)
  refine ⟨fun i x => l.read i x ∨ r.read i x,fun i x => (l.test i x).or (r.test i x),
    fun {_ _} w => w.elim (fun p => l.typed p) (fun p => r.typed p),?_,?_⟩
  · have bad {i x y} (a : l.read i x) (b : r.read i y) : False := by
      obtain ⟨_,m⟩ := u _ _ a
      obtain ⟨_,n⟩ := v _ _ b
      exact tag₀₁ _ (m.injective n).1
    rintro i x y (p|p) (q|q)
    · exact l.single p q
    · exact (bad p q).elim
    · exact (bad q p).elim
    exact r.single p q
  intro x
  rw [l.covers,r.covers,exists_or]

theorem Small.product (h : Small S) (k : Small T) :
    Small (fun z => ∃ x y, S x ∧ T y ∧ z = pair x y) := by
  obtain ⟨l⟩ := h
  obtain ⟨r⟩ := k
  let R (i z : Obj A) := ∃ j k x y, l.read j x ∧ r.read k y ∧ Triangle.Join j k i ∧ z = pair x y
  have d : Binary R := by
    intro X Γ i z p q
    refine exFour ?_ ?_
    · rintro u j k x y ⟨a,b,_⟩
      obtain ⟨c,d⟩ := l.typed a
      obtain ⟨e,f⟩ := r.typed b
      exact ⟨(omega_L _).down c,(omega_L _).down e,d,f⟩
    intro Y Δ π m j k x y a b c t
    exact (l.test a c).and ((r.test b t).and ((join_def a b (p.comp m)).and
      (Def.pair (q.comp m) c t)))
  refine ⟨R,d,?_,?_,?_⟩
  · rintro i z ⟨j,k,x,y,a,b,c,rfl⟩
    obtain ⟨u,v⟩ := l.typed a
    obtain ⟨w,t⟩ := r.typed b
    exact ⟨c.finite u w,v.pair t⟩
  · rintro i z w ⟨j,k,x,y,a,b,c,rfl⟩ ⟨u,v,t,s,p,q,d,rfl⟩
    obtain ⟨rfl,rfl⟩ := c.injective d
    exact congrArg₂ pair (l.single a p) (r.single b q)
  intro z
  constructor
  · rintro ⟨x,y,a,b,rfl⟩
    obtain ⟨j,u⟩ := (l.covers _).mp a
    obtain ⟨k,v⟩ := (r.covers _).mp b
    obtain ⟨i,t⟩ := Triangle.join (member_ord (omega_ord A) (l.typed u).1)
      (member_ord (omega_ord A) (r.typed v).1)
    exact ⟨_,_,_,_,_,u,v,t,rfl⟩
  rintro ⟨_,_,_,x,y,a,b,_,p⟩
  exact ⟨x,y,l.exact a,r.exact b,p⟩

#print axioms Small.product
#print axioms Small.collect
#print axioms Small.surj

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
