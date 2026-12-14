import OneYTruth.Gap.SetTreeRequests

/-!
# Numeric codes for internal Skolem calls

Each constructor increases the code. It is therefore enough to invoke
induction on internal ordinals to obtain determinism.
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


namespace Requests
open Triangle
variable {i j x y z u v d t r c : Obj A} {p q : X → Obj A}

abbrev Nat (x : Obj A) := mem x (omega A)

theorem bit_above (p : Bit b x z) : mem x z := by
  obtain ⟨_,_,h,k⟩ := p
  exact k.above ((h _).mpr (.inr rfl))

theorem join_above (h : Join x y z) : mem x z ∧ mem y z := by
  have t {x y a b : Obj A} (p : Rank x y a) (k : Bit b a z) : mem x z ∧ mem y z := by
    have w := bit_above k
    have v : mem x z := (rank_bound _ _ _ p).elim (k.ord.1 _ w _) (fun e => e.symm ▸ w)
    exact ⟨v,p.1.2.elim (k.ord.1 _ v _) (fun e => e.symm ▸ v)⟩
  rcases h with ⟨_,r,k⟩|⟨_,r,k⟩
  · exact t r k
  exact (t r k).symm

def Tag (b x z : Obj A) := ∃ v, Bit b x v ∧ Bit (tag₁ A) v z
def Fork (i j z : Obj A) := ∃ r, Join i j r ∧ Tag (tag₀ A) r z
def Call (i z : Obj A) := Tag (tag₁ A) i z
def Leaf (i z : Obj A) := Bit (tag₀ A) i z

theorem Tag.ord (p : Tag b x z) : Ord z := by obtain ⟨_,_,k⟩ := p; exact k.ord
theorem Tag.above (p : Tag b x z) : mem x z := by
  obtain ⟨_,h,k⟩ := p
  exact k.ord.1 _ (bit_above k) _ (bit_above h)

theorem Fork.above (p : Fork i j z) : mem i z ∧ mem j z := by
  obtain ⟨_,h,k⟩ := p
  exact (join_above h).imp (k.ord.1 _ k.above _) (k.ord.1 _ k.above _)

theorem Tag.injective (p : Tag b x z) (q : Tag c y z) : b = c ∧ x = y := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,u,v⟩ := q
  obtain rfl := (k.injective v).2
  exact h.injective u

theorem Fork.injective (p : Fork i j z) (q : Fork x y z) : i = x ∧ j = y := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,u,v⟩ := q
  obtain rfl := (k.injective v).2
  exact h.injective u

theorem Leaf.noTag (p : Leaf i z) (q : Tag b x z) : False := by
  obtain ⟨_,_,k⟩ := q
  exact tag₀₁ _ (Bit.injective p k).1

theorem Leaf.noFork (p : Leaf i z) (q : Fork x y z) : False := by
  obtain ⟨_,_,k⟩ := q
  exact p.noTag k

theorem Fork.noCall (p : Fork x y z) (q : Call i z) : False := by
  obtain ⟨_,_,k⟩ := p
  exact tag₀₁ _ (k.injective q).1

theorem tag_num (h : Nat x) (e : b = tag₀ A ∨ b = tag₁ A) : ∃ z, Nat z ∧ Tag b x z := by
  obtain ⟨u,p⟩ := bit (member_ord (omega_ord A) h) e
  obtain ⟨z,q⟩ := bit p.ord (.inr rfl)
  exact ⟨z,q.finite (p.finite h),_,p,q⟩

theorem fork_num (h : Nat x) (k : Nat y) : ∃ z, Nat z ∧ Fork x y z := by
  obtain ⟨u,p⟩ := Triangle.join (member_ord (omega_ord A) h) (member_ord (omega_ord A) k)
  obtain ⟨z,a,b⟩ := tag_num (p.finite h k) (.inl rfl)
  exact ⟨z,a,_,p,b⟩

theorem tag_def (h : L b) (a : Term Γ f) (c : Term Γ g) :
    Def Γ (fun t => Tag b (f t) (g t)) := by
  have d : Def Γ (fun t => ∃ r, L r ∧ Bit b (f t) r ∧ Bit (tag₁ A) r (g t)) := by
    refine exL ?_
    intro Y Δ π m r l
    exact (bit_def h (a.comp m) l).and (bit_def (num_L _ _) l (c.comp m))
  exact d.congr fun _ => exists_congr fun _ => and_iff_right_of_imp fun e => ord_L e.1.ord

theorem fork_def (a : Term Γ f) (b : Term Γ g) (c : Term Γ k) :
    Def Γ (fun t => Fork (f t) (g t) (k t)) := by
  have d : Def Γ (fun t => ∃ r, L r ∧ Join (f t) (g t) r ∧ Tag (tag₀ A) r (k t)) := by
    refine exL ?_
    intro Y Δ π m r l
    exact (join_def (a.comp m) (b.comp m) l).and (tag_def (num_L _ _) l (c.comp m))
  exact d.congr fun _ => exists_congr fun _ => and_iff_right_of_imp fun e => ord_L e.1.ord

variable {S : Obj A → Prop} {R : Obj A → Obj A → Prop} (l : Listing S)

def Act (l : Listing S) (R : Obj A → Obj A → Prop) (g i z : Obj A) :=
  (∃ j, Nat j ∧ Leaf j i ∧ l.read j z) ∨
  (∃ j k x y, Fork j k i ∧ Graph.Entry (V A) g j x ∧ Graph.Entry (V A) g k y ∧
    z = pair x y) ∨
  (∃ j, Nat j ∧ Call j i ∧ ∃ x, L x ∧ Graph.Entry (V A) g j x ∧ Letters.Select (R x) z)

def ValidGraph (l : Listing S) (R : Obj A → Obj A → Prop) (g : Obj A) :=
  ∀ i z, Graph.Entry (V A) g i z → Nat i ∧ Act l R g i z

def Reads (l : Listing S) (R : Obj A → Obj A → Prop) (i z : Obj A) :=
  L i ∧ L z ∧ ∃ g, L g ∧ ValidGraph l R g ∧ Graph.Entry (V A) g i z

theorem act_def (r : Binary R) (h : Term Γ f) (a : Term Γ g) (b : Term Γ k) :
    Def Γ (fun z => Act l R (f z) (g z) (k z)) := by
  refine Def.or (exMem (Term.const (omega_L A)) ?_) (Def.or (exFour ?_ ?_)
    (exMem (Term.const (omega_L A)) ?_))
  · intro Y Δ π m j t
    exact (bit_def (num_L _ _) t (a.comp m)).and (l.test t (b.comp m))
  · rintro z i j x y ⟨_,p,q,_⟩
    obtain ⟨u,v⟩ := coords (h.inside z) p
    obtain ⟨c,d⟩ := coords (h.inside z) q
    exact ⟨u,c,v,d⟩
  · intro Y Δ π m i j x y t u v w
    let e := h.comp m
    exact (fork_def t u (a.comp m)).and ((Def.entry e t v).and ((Def.entry e u w).and
      (Def.pair (b.comp m) v w)))
  intro Y Δ π m j t
  refine (tag_def (num_L _ _) t (a.comp m)).and (exL ?_)
  intro Z Θ ρ n x u
  exact (Def.entry (h.comp (m.trans n)) (t.comp n) u).and
    (select_def (R := fun z => R (x z)) (b.comp (m.trans n))
      (fun {_ _} _ s {_} v => r (u.comp s) v))

theorem reads_def (r : Binary R) : Binary (Reads l R) := by
  intro X Γ i z a b
  have h : Def Γ (fun y => ∃ g, L g ∧ ValidGraph l R g ∧ Graph.Entry (V A) g (i y) (z y)) := by
    refine exL ?_
    intro Y Δ π m g k
    refine Def.and (allEntry k ?_) (Def.entry k (a.comp m) (b.comp m))
    intro Z Θ ρ n x y t u
    exact (Def.mem t (.const (omega_L _))).and (act_def l r (k.comp n) t u)
  exact h.congr fun y => ((and_iff_right (a.inside y)).trans
    (and_iff_right (b.inside y))).symm

theorem reads_outer (r : Binary R) : Relation (Reads l R) := by
  intro X Γ i z a b
  refine (Binary.pull (R := Reads l R) (reads_def l r) a b).congr fun _ => ?_
  exact ⟨fun e => e.2.2,fun e => ⟨e.1,e.2.1,e⟩⟩

variable {l : Listing S}
theorem Reads.num (h : Reads l R i x) : Nat i := by
  obtain ⟨_,_,_,_,p,k⟩ := h
  exact (p _ _ k).1

theorem read_entry (a : L t) (h : ValidGraph l R t) (k : Graph.Entry (V A) t i x) :
    Reads l R i x :=
  ⟨(coords a k).1,(coords a k).2,t,a,h,k⟩

theorem single (r : Binary R) : ∀ i x y, Reads l R i x → Reads l R i y → x = y := by
  let P (i : Obj A) := ∀ x y, Reads l R i x → Reads l R i y → x = y
  have d : Property P := by
    intro X Γ i h
    refine allObj ?_
    intro Y Δ π m x u
    refine allObj ?_
    intro Z Θ ρ n y v
    let α := h.comp (m.trans n)
    exact (reads_outer l r α (u.expr.comp n)).imp
      ((reads_outer l r α v.expr).imp ((u.expr.comp n).eq v.expr))
  refine Property.induct (P := P) d ?_
  rintro i prev x y ⟨_,_,g,a,h,m⟩ ⟨_,_,f,b,k,n⟩
  have eq {j x y} (p : mem j i) (u : Graph.Entry (V A) g j x) (v : Graph.Entry (V A) f j y) :
      x = y := prev j p _ _ (read_entry a h u) (read_entry b k v)
  rcases (h _ _ m).2 with ⟨_,_,s,p⟩|⟨_,_,_,_,s,p,q,rfl⟩|⟨_,_,s,_,_,p,q⟩ <;>
    rcases (k _ _ n).2 with ⟨_,_,w,t⟩|⟨_,_,_,_,w,t,u,rfl⟩|⟨_,_,w,_,_,t,u⟩
  · obtain rfl := (Bit.injective s w).2
    exact l.single p t
  · exact (s.noFork w).elim
  · exact (s.noTag w).elim
  · exact (w.noFork s).elim
  · obtain ⟨rfl,rfl⟩ := s.injective w
    exact congrArg₂ pair (eq s.above.1 p t) (eq s.above.2 q u)
  · exact (s.noCall w).elim
  · exact (w.noTag s).elim
  · exact (w.noCall s).elim
  obtain rfl := (Tag.injective s w).2
  obtain rfl := eq (Tag.above s) p t
  exact Letters.Select.single q u

#print axioms single
end Requests

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
