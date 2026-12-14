import OneYTruth.Gap.SetTreeBasic

/-!
# Uniformly adjoining families with a common support

Given a diagram and an internal relation, add one root for each
internal number, pointing at the indicated old nodes. Unlike unrestricted
replacement, the values of this family share a single coded support.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

def Family (A : Arithmetic W D) (P : N → N → Prop) :=
  ∀ {X : Type} {Γ : Ctx D X} {u v : X → N},
    Term Γ.num u → Term Γ.num v → Def A Γ (fun x => P (u x) (v x))

def Grow (g : Diagram A) (P : N → N → Prop) (i j : N) :=
  Side g A.raw.zero i j ∨ ∃ x y, A.raw.pair A.raw.zero x = i ∧
    A.raw.pair (A.raw.S A.raw.zero) y = j ∧ P x y

theorem enlarge (g : Diagram A) {P : N → N → Prop} (d : Family A P) :
    ∃ h : Diagram A,
      (∀ i, node h (A.raw.pair A.raw.zero i) = node g i) ∧
      (∀ i z, mem z (node h (A.raw.pair (A.raw.S A.raw.zero) i)) ↔
        ∃ j, P j i ∧ node g j = z) := by
  let a := A.raw.zero
  let b := A.raw.S a
  have n : b ≠ a := A.succ_ne _
  have t : Family A (Grow g P) := by
    intro X Γ u v l k
    refine (def_side g a l k).or (exN ?_)
    intro Y Δ π m x s
    refine exN ?_
    intro Z Θ ρ o y r
    exact (Def.pair A (Term.const _) (o.num s) ((m.trans o).num l)).and
      ((Def.pair A (Term.const _) r ((m.trans o).num k)).and (d (o.num s) r))
  obtain ⟨c,e⟩ := encode (A := A) (P := Grow g P) (fun _ _ => t)
  have left (i j) : Edge A c i (A.raw.pair a j) ↔ Side g a i (A.raw.pair a j) :=
    (e _ _).trans (or_iff_left (fun ⟨_,_,_,k,_⟩ => n (pair_inj A k).1))
  have right (i j) : Edge A c i (A.raw.pair b j) ↔
      ∃ x, P x j ∧ A.raw.pair a x = i := by
    refine (e _ _).trans ((or_iff_right (side_false n.symm)).trans ?_)
    constructor
    · rintro ⟨x,y,l,k,h⟩
      obtain rfl := (pair_inj A k).2
      exact ⟨_,h,l⟩
    exact fun ⟨x,h,l⟩ => ⟨_,_,l,rfl,h⟩
  have wf : Induct D (Edge A c) := by
    intro F f k i
    apply k
    intro y l
    rcases (e _ _).mp l with ⟨x,_,rfl,_⟩|⟨x,_,rfl,_⟩ <;> exact side_induct left f k _
  let h : Diagram A := ⟨c,wf⟩
  have same (i) : node h (A.raw.pair a i) = node g i :=
    (node_map (g := g) (h := h) (A.raw.pair a) (fun l k => Def.pair A (Term.const _) l k)
      (fun u v => (left v u).trans side_node) i).symm
  refine ⟨h,same,fun i z => mem_node.trans ⟨?_,?_⟩⟩
  · rintro ⟨j,l,rfl⟩
    obtain ⟨x,m,rfl⟩ := (right _ _).mp l
    exact ⟨_,m,(same _).symm⟩
  rintro ⟨j,l,rfl⟩
  exact ⟨_,(right _ _).mpr ⟨_,l,rfl⟩,same _⟩

theorem family (g : Diagram A) {P : N → N → Prop} (d : Family A P) :
    ∃ a : Obj A, ∀ z, mem z a ↔ ∃ i, ∀ u, mem u z ↔ ∃ j, P j i ∧ node g j = u := by
  obtain ⟨h,_,r⟩ := enlarge g d
  let b := A.raw.S A.raw.zero
  have p : Def A (single D) (fun y => ∃ i, A.raw.pair b i = y) := by
    refine exN ?_
    intro Y Δ π m i l
    exact Def.pair A (Term.const b) l (m.num (arg D))
  obtain ⟨a,s⟩ := box h p.close
  refine ⟨a,fun z => (s _).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨i,rfl⟩,rfl⟩
    exact ⟨_,r i⟩
  rintro ⟨i,t⟩
  exact ⟨_,⟨i,rfl⟩,ext fun u => (r i u).trans (t u).symm⟩

theorem doubles (g : Diagram A) :
    ∃ h : Diagram A, ∀ i j, node h (A.raw.pair (A.raw.S A.raw.zero) (A.raw.pair i j)) =
        double (node g i) (node g j) := by
  obtain ⟨h,_,s⟩ := enlarge g (P := fun i j => A.raw.left j = i ∨ A.raw.right j = i)
    (fun a b => (Def.left A b a).or (Def.right A b a))
  refine ⟨h,fun i j => ext fun z => (s _ _).trans ?_⟩
  rw [mem_double,A.raw.left_pair,A.raw.right_pair]
  constructor
  · rintro ⟨v,(rfl|rfl),rfl⟩
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr rfl,rfl⟩

theorem pairs (g : Diagram A) :
    ∃ h : Diagram A, ∀ i j, ∃ k, node h k = pair (node g i) (node g j) := by
  obtain ⟨s,l⟩ := doubles g
  obtain ⟨h,k⟩ := doubles s
  refine ⟨h,fun i j => ?_⟩
  unfold pair
  rw [← l,← l,← k]
  exact ⟨_,rfl⟩

theorem common (x y : Obj A) :
    ∃ g : Diagram A, (∀ z, mem z x → ∃ i, node g i = z) ∧
      (∀ z, mem z y → ∃ i, node g i = z) := by
  obtain ⟨⟨g,i⟩,rfl⟩ := points x
  obtain ⟨⟨h,j⟩,rfl⟩ := points y
  obtain ⟨k,l,r⟩ := combine g h (A.succ_ne A.raw.zero)
  refine ⟨k,fun z m => ?_,fun z m => ?_⟩
  · obtain ⟨v,_,rfl⟩ := mem_elem.mp m
    exact ⟨_,(l _).symm⟩
  obtain ⟨v,_,rfl⟩ := mem_elem.mp m
  exact ⟨_,(r _).symm⟩

theorem product_bound (x y : Obj A) :
    ∃ t : Obj A, ∀ i j, mem i x → mem j y → mem (pair i j) t := by
  obtain ⟨g,l,r⟩ := common x y
  obtain ⟨h,k⟩ := pairs g
  obtain ⟨t,m⟩ := cover h
  refine ⟨t,fun i j s u => ?_⟩
  obtain ⟨a,rfl⟩ := l _ s
  obtain ⟨b,rfl⟩ := r _ u
  exact (m _).mpr (k a b)

#print axioms family
#print axioms product_bound

end OmegaY.PTO.Gap.SetTree
