import OneYTruth.Gap.PacketTower
import OneYTruth.Gap.BoundedDef

/-!
# Arbitrarily many fixed parameters in a certified successor

Build a single internally coded valuation of a list of parameters.
The last position is reserved for the distinguished variable; a slot
may refer to it any number of times. This argument needs no bound on
the lengths already present in the valuation domain.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Reduct Function Parse
variable {U : Type} {V : ℕ → U → U → Prop} {a d t b : U} {q : Formula}

namespace Truth
theorem list_params (H : HeadData V) (r : RowTest V a d t)
    (p : ℕ → Inside V a) (k : ℕ) :
    ∃ v n, Mem V v d ∧ Graph.OnDomain V v n ∧ FiniteOrd V n ∧
      ∃ e : ℕ → U, ∀ j, j < k → Graph.Entry V v (e j) (p j).val := by
  induction k with
  | zero =>
    obtain ⟨v,n,w,l,h⟩ := start r
    exact ⟨v,n,w,l,h,fun _ => n,fun j e => (Nat.not_lt_zero _ e).elim⟩
  | succ k ih =>
    obtain ⟨v,n,w,l,_,e,h⟩ := ih
    obtain ⟨v',n',w',_,l',h',_,s,g⟩ := r.1.push H w l (p k).property
    refine ⟨v',n',w',l',h',update e k n,fun j b => ?_⟩
    rcases (Nat.lt_succ_iff.mp b).lt_or_eq with a|rfl
    · rw [update_of_ne a.ne]; exact g _ _ (h j a)
    rwa [update_self]

theorem comprehension (H : HeadData V) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t)
    (σ : Inside V a → ℕ → Inside V a) (p : ℕ → Inside V a)
    (fit : ∀ j, j < width q → (∀ x, σ x j = x) ∨ (∀ x, σ x j = p j))
    (m : Matrix false q) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val = z ∧ EdgeCode.Sat (inner V a) q (σ x) := by
  classical
  obtain ⟨v,n,w,l,h,e,s⟩ := list_params H r p (width q)
  obtain ⟨k,c,hk⟩ := finite_succ H h
  let choose := fun j => j < width q ∧ ∀ x, σ x j = p j
  let slot := fun j => if choose j then e j else n
  let ρ := fun x j => if choose j then p j else x
  obtain ⟨f,u,y⟩ := represent H r m k hk slot (by
    intro j
    apply (c _).mpr
    unfold slot
    split
    · next a => exact .inl (l.domain (s j a.1))
    exact .inr rfl)
  obtain ⟨g,a',o⟩ := next.2 f v ⟨w,n,k,l,c,u⟩
  have valid (x : Inside V a) {z : U} (ad : Mem V z d) (ap : Val.Append V v x.val z) :
      Graph.Entry V t f z ↔ EdgeCode.Sat (inner V a) q (σ x) := by
    have ma : Match V a z slot (ρ x) := by
      intro j
      apply (ap.entry H l).mpr
      simp only [slot,ρ]
      split
      · next a => exact .inl (s _ a.1)
      exact .inr ⟨rfl,rfl⟩
    refine (y _ ad (push_length H r ad l c ap) _ ma).trans ?_
    apply (Ren.identity q).transfer _ (fun _ _ => rfl)
    intro i o
    have l := BoundedDef.free_lt o
    change ρ x i = σ x i
    unfold ρ
    split
    · next a => exact (a.2 x).symm
    next a => exact ((fit _ l).resolve_right fun e => a ⟨l,e⟩) x |>.symm
  refine ⟨g,a',fun z => (o z).trans ?_⟩
  constructor
  · rintro ⟨l,u,k,j,w⟩
    exact ⟨⟨z,l⟩,rfl,(valid ⟨z,l⟩ k j).mp w⟩
  rintro ⟨x,rfl,q⟩
  obtain ⟨z,u,b⟩ := r.1.2.2 _ w _ x.property
  exact ⟨x.property,z,u,b,(valid x u b).mpr q⟩

end Truth

namespace BoundedDef
variable {S : Type} {Γ : Set (S × U → U)} {P : S × U → Prop}

def Available (V : ℕ → U → U → Prop) (Γ : Set (S × U → U)) (s : S) (a : U) :=
  ∀ h ∈ Γ, (∀ x, h (s,x) = x) ∨ ∃ y, Mem V y a ∧ ∀ x, h (s,x) = y

theorem matrix {p : Formula} (m : Matrix true p) : Matrix false p := by
  induction m with
  | eq => exact .eq _ _
  | mem => exact .mem _ _
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | exists' _ e => cases e
  | bd _ _ e _ ih => exact .bd _ _ e ih

theorem placement (H : HeadData V) (w : Def V Γ P) :
    ∃ B : Finset U, ∀ s a b d t, Head.Trans V a → (∀ u ∈ B, Mem V u a) →
      Available V Γ s a → Truth.RowTest V a d t → Levels.Def V (Truth.tests V) b a d t →
      ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ P (s,z) := by
  classical
  obtain ⟨φ,m,e,term,read⟩ := w
  have support (i) : ∃ u, e i ∈ Γ ∨ ∀ z, e i z = u := by
    rcases term i with t|⟨u,t⟩
    · exact ⟨H.omega,.inl t⟩
    exact ⟨u,.inr t⟩
  choose θ et using support
  refine ⟨insert H.omega ((Finset.range (width φ)).image θ),?_⟩
  intro s a b d t tr par av row step
  let v : Inside V a := ⟨H.omega,par _ (Finset.mem_insert_self ..)⟩
  have ok (i) : ∃ p : Inside V a, i < width φ →
      (∀ x, e i (s,x) = x) ∨ (∀ x, e i (s,x) = p.val) := by
    by_cases l : i < width φ
    · rcases et i with h|h
      · rcases av _ h with h|⟨u,y,h⟩
        · exact ⟨v,fun _ => .inl h⟩
        exact ⟨⟨_,y⟩,fun _ => .inr h⟩
      exact ⟨⟨θ i,par _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem θ (Finset.mem_range.mpr l)))⟩,fun _ => .inr fun _ => h _⟩
    exact ⟨v,fun t => (l t).elim⟩
  choose p hp using ok
  let ρ := fun (x : Inside V a) i => if ∀ z, e i (s,z) = z then x else p i
  obtain ⟨g,r,k⟩ := Truth.comprehension H row step ρ p (q := φ) (by
    intro i l
    by_cases h : ∀ z, e i (s,z) = z
    · exact .inl fun _ => if_pos h
    exact .inr fun _ => if_neg h) (matrix m)
  have test (x : Inside V a) : EdgeCode.Sat (inner V a) φ (ρ x) ↔ P (s,x.val) := by
    let u : Inside V a ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    apply Iff.trans (m.absolute u (T := V) (fun _ _ => Iff.rfl)
      (fun y z m => ⟨⟨z,tr _ y.property _ m⟩,rfl⟩)
      (ρ := u ∘ ρ x) (E := fun _ => True) (θ := fun _ _ => False) (fun _ => rfl))
    refine Iff.trans ?_ (read (s,x.val))
    apply (Ren.identity φ).transfer _ (fun _ _ => rfl)
    intro i l
    change (ρ x i).val = e i (s,x.val)
    unfold ρ
    split
    · next h => exact (h _).symm
    next h => exact ((hp _ (free_lt l)).resolve_left h _).symm
  refine ⟨g,r,fun z => (k z).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,t⟩; exact ⟨x.property,(test _).mp t⟩
  exact fun ⟨l,r⟩ => ⟨⟨z,l⟩,rfl,(test ⟨z,l⟩).mpr r⟩

end BoundedDef
#print axioms Truth.comprehension
#print axioms BoundedDef.placement
end OmegaY.PTO.Gap.Thin
