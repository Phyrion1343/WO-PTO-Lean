import OneYTruth.Gap.SetTreeCollapse

/-!
# A countable support closed under adjunction

Add number-coded nodes for the empty set and for x ∪ {y}. A new
adjunction node has both arguments at strictly smaller indices. The
edge to an old member of x is obtained by the least reachability
predicate, computed by full comprehension. This supplies a common
bound for all internally finite subsets of any given set.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

namespace Closure

def old (A : Arithmetic W D) (i : N) := A.raw.S (A.raw.pair A.raw.zero i)
def join (A : Arithmetic W D) (i j : N) :=
  A.raw.S (A.raw.pair (A.raw.S A.raw.zero) (A.raw.pair i j))

theorem old_inj (A : Arithmetic W D) : Injective (old A) :=
  fun _ _ h => (pair_inj A (A.succ_inj h)).2

theorem join_inj {i j x y : N} (h : join A i j = join A x y) : i = x ∧ j = y :=
  pair_inj A (pair_inj A (A.succ_inj h)).2

theorem apart {i j x : N} : join A i j ≠ old A x :=
  fun h => A.succ_ne _ (pair_inj A (A.succ_inj h)).1

theorem lt_join (A : Arithmetic W D) (i j : N) :
    W lessIndex i (join A i j) ∧ W lessIndex j (join A i j) := by
  have left (x y) : W lessIndex x (A.raw.pair x y) ∨ x = A.raw.pair x y := by
    by_cases t : W lessIndex x (A.raw.pair x y)
    · exact .inl t
    exact .inr (A.linear.trichotomous _ _ t (A.raw.left_le _ _))
  have right (x y) : W lessIndex y (A.raw.pair x y) ∨ y = A.raw.pair x y := by
    by_cases t : W lessIndex y (A.raw.pair x y)
    · exact .inl t
    exact .inr (A.linear.trichotomous _ _ t (A.raw.right_le _ _))
  have push {x y z} (a : W lessIndex x y ∨ x = y) (b : W lessIndex y z) : W lessIndex x z :=
    a.elim (fun t => A.linear.trans _ _ _ t b) (fun t => t.symm ▸ b)
  have k := push (right (A.raw.S A.raw.zero) (A.raw.pair i j)) (A.lt_succ _)
  exact ⟨push (left i j) k,push (right i j) k⟩

theorem old_def (A : Arithmetic W D) (a : Term Γ.num u) (b : Term Γ.num v) :
    Def A Γ (fun x => old A (u x) = v x) := by
  have d : Def A Γ (fun x => ∃ y, A.raw.pair A.raw.zero (u x) = y ∧ A.raw.S y = v x) := by
    refine exN ?_
    intro Y Δ π m y k
    exact (Def.pair A (Term.const _) (m.num a) k).and (Def.succ A k (m.num b))
  exact d.congr fun _ => by simp [old]

theorem join_def (A : Arithmetic W D)
    (a : Term Γ.num u) (b : Term Γ.num v) (c : Term Γ.num w) :
    Def A Γ (fun x => join A (u x) (v x) = w x) := by
  have d : Def A Γ (fun x => ∃ y, A.raw.pair (u x) (v x) = y ∧
      ∃ z, A.raw.pair (A.raw.S A.raw.zero) y = z ∧ A.raw.S z = w x) := by
    refine exN ?_
    intro Y Δ π m y k
    refine (Def.pair A (m.num a) (m.num b) k).and (exN ?_)
    intro Z Θ ρ n z l
    exact (Def.pair A (Term.const _) (n.num k) l).and
      (Def.succ A l ((m.trans n).num c))
  exact d.congr fun _ => by simp [join]

def Direct (g : Diagram A) (j i : N) :=
  (∃ x y, old A x = j ∧ old A y = i ∧ Link g x y) ∨ ∃ x, join A x j = i

def Reach (g : Diagram A) (j i : N) := ∀ r : R D,
  (∀ u, Direct g j u → r.val u) →
    (∀ u y w, join A u y = w → r.val u → r.val w) → r.val i

theorem direct_def (g : Diagram A) : Family A (Direct g) := by
  intro X Γ u v a b
  refine Def.or (exN ?_) (exN ?_)
  · intro Y Δ π m x l
    refine exN ?_
    intro Z Θ ρ n y k
    exact (old_def A (n.num l) ((m.trans n).num a)).and
      ((old_def A k ((m.trans n).num b)).and (Def.edge A (Term.const g.rel) (n.num l) k))
  intro Y Δ π m x l
  exact join_def A l (m.num a) (m.num b)

theorem reach_def (g : Diagram A) : Family A (Reach g) := by
  intro X Γ u v a b
  refine allR ?_
  intro Y Δ π m p r
  refine Def.imp (allN ?_) (Def.imp (allN ?_) (Def.mem A (m.num b) r))
  · intro Z Θ ρ n i l
    exact (direct_def g ((m.trans n).num a) l).imp (Def.mem A l (n.real r))
  intro Z Θ ρ n i l
  refine allN ?_
  intro S Ξ τ t y k
  refine allN ?_
  intro T Λ σ o w f
  let h := t.trans o
  exact (join_def A (h.num l) (o.num k) f).imp
    ((Def.mem A (h.num l) ((n.trans h).real r)).imp (Def.mem A f ((n.trans h).real r)))

variable {g : Diagram A} {i j : N}

theorem direct (t : Direct g j i) : Reach g j i := fun _ a _ => a _ t

theorem more (t : Reach g j i) (y : N) : Reach g j (join A i y) :=
  fun r a b => b _ _ _ rfl (t r a b)

theorem reach (g : Diagram A) (j i : N) :
    Reach g j i ↔ Direct g j i ∨ ∃ x y, join A x y = i ∧ Reach g j x := by
  let P (i : N) := Direct g j i ∨ ∃ x y, join A x y = i ∧ Reach g j x
  have d : Def A (single D) P := by
    refine (direct_def g (Term.const j) (arg D)).or (exN ?_)
    intro Y Δ π m x l
    refine exN ?_
    intro Z Θ ρ n y k
    exact (join_def A (n.num l) k ((m.trans n).num (arg D))).and
      (reach_def g (Term.const _) (n.num l))
  have t (u) (h : P u) : Reach g j u := by
    rcases h with v|⟨x,y,rfl,h⟩
    · exact direct v
    exact more h _
  exact ⟨fun h => h ⟨P,d.close⟩ (fun _ b => .inl b)
    (fun x y w e q => .inr ⟨x,y,e,t x q⟩),t i⟩

theorem reach_old (g : Diagram A) (j x : N) :
    Reach g j (old A x) ↔ ∃ k, Link g k x ∧ old A k = j := by
  rw [reach]
  constructor
  · rintro ((⟨k,l,h,e,t⟩|⟨a,u⟩)|⟨a,b,u,_⟩)
    · obtain rfl := old_inj A e
      exact ⟨_,t,h⟩
    · exact (apart u).elim
    exact (apart u).elim
  exact fun ⟨k,h,e⟩ => .inl (.inl ⟨_,_,e,rfl,h⟩)

theorem reach_join (g : Diagram A) (j x y : N) :
    Reach g j (join A x y) ↔ Reach g j x ∨ j = y := by
  rw [reach]
  constructor
  · rintro ((⟨k,l,h,e,t⟩|⟨a,u⟩)|⟨a,b,u,v⟩)
    · exact (apart e.symm).elim
    · exact .inr (join_inj u).2
    exact .inl ((join_inj u).1 ▸ v)
  rintro (t|rfl)
  · exact .inr ⟨_,_,rfl,t⟩
  exact .inl (.inr ⟨_,rfl⟩)

theorem reach_induct (g : Diagram A) : Induct D (Reach g) := by
  intro P p f
  have b (i) : P (old A i) := by
    apply g.ind _ (pull (A := A) (f := old A) (fun l r => old_def A l r) p) _ i
    intro x t
    apply f
    intro j a
    obtain ⟨k,l,rfl⟩ := (reach_old _ _ _).mp a
    exact t k l
  have d : Def A (single D) (fun i => ∀ j, Reach g j i → P j) := by
    refine allN ?_
    intro Y Δ π m j a
    exact (reach_def g a (m.num (arg D))).imp (Def.mem A a (Term.const (⟨P,p⟩ : R D)))
  refine fun i => f i (A.nat_induct _ d.close ?_ i)
  intro i h j t
  rcases (reach _ _ _).mp t with (⟨x,y,rfl,_,_⟩|⟨x,rfl⟩)|⟨x,y,rfl,k⟩
  · exact b _
  · exact f _ (h _ (lt_join _ _ _).2)
  exact h _ (lt_join _ _ _).1 _ k

theorem exists_graph (g : Diagram A) :
    ∃ h : Diagram A, ∀ i j, Link h i j ↔ Reach g i j := by
  obtain ⟨r,e⟩ := encode (A := A) (P := Reach g) (fun _ _ => reach_def g)
  have q : Edge A r = Reach g := funext fun i => funext fun j => propext (e i j)
  exact ⟨⟨r,q.symm ▸ reach_induct g⟩,e⟩

structure Basis (g : Diagram A) where
  graph : Diagram A
  spec : ∀ i j, Link graph i j ↔ Reach g i j

namespace Basis
variable (b : Basis g)

theorem keep (i : N) : node b.graph (old A i) = node g i :=
  (node_map (h := b.graph) (g := g) (old A) (fun l r => old_def A l r)
    (fun _ _ => (b.spec _ _).trans (reach_old _ _ _)) i).symm

theorem empty (x : Obj A) : ¬mem x (node b.graph A.raw.zero) := by
  intro t
  obtain ⟨i,l,_⟩ := mem_node.mp t
  rcases (reach _ _ _).mp ((b.spec _ _).mp l) with (⟨_,_,_,e,_⟩|⟨_,e⟩)|⟨_,_,e,_⟩ <;>
    exact A.succ_ne _ e

theorem insert (i j) (x : Obj A) :
    mem x (node b.graph (join A i j)) ↔ mem x (node b.graph i) ∨ x = node b.graph j := by
  rw [mem_node,mem_node]
  constructor
  · rintro ⟨k,l,rfl⟩
    rcases (reach_join _ _ _ _).mp ((b.spec _ _).mp l) with a|rfl
    · exact .inl ⟨_,(b.spec _ _).mpr a,rfl⟩
    exact .inr rfl
  rintro (⟨k,l,rfl⟩|rfl)
  · exact ⟨_,(b.spec _ _).mpr ((reach_join _ _ _ _).mpr (.inl ((b.spec _ _).mp l))),rfl⟩
  exact ⟨_,(b.spec _ _).mpr ((reach_join _ _ _ _).mpr (.inr rfl)),rfl⟩

end Basis

#print axioms exists_graph
#print axioms Basis.insert

end Closure

end OmegaY.PTO.Gap.SetTree
