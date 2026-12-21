import OneYTruth.WeakTR.RealTags

/-! One class section well-orders all real names extensionally and has minima for every class section. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Choice
open Letters


variable {U V W U' V' : Real A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem tags (h : Joined (universeOf A) U V W) (i : N) :
    (B.mem (A.raw.pair i i) W.val ↔ B.mem i U.val) ∧
    (B.mem (A.raw.pair i (A.raw.S i)) W.val ↔ B.mem i V.val) := by
  change Joined B U.val V.val W.val at h
  have n : i ≠ A.raw.S i := by
    intro e
    have q := A.lt_succ i
    rw [← e] at q
    exact A.linear.irrefl _ q
  unfold Joined at h
  rw [h (A.raw.pair i i),h (A.raw.pair i (A.raw.S i))]
  simp [A.raw.fst_graph,A.raw.snd_graph,A.raw.succ_graph,
    A.raw.left_pair,A.raw.right_pair,n,n.symm]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem unique (h : Joined (universeOf A) U V W) (k : Joined (universeOf A) U' V' W) :
    unbox A U = unbox A U' ∧ unbox A V = unbox A V' := by
  exact ⟨(obj_ext _).mpr (funext fun i => propext ((tags h i).1.symm.trans (tags k i).1)),
    (obj_ext _).mpr (funext fun i => propext ((tags h i).2.symm.trans (tags k i).2))⟩

def Mark (z : Obj A) :=
  ∃ x, L x ∧ IsReal x ∧ ∃ y, L y ∧ IsReal y ∧ JoinedAt x y z ∧ Early x y

theorem mark_def (A : Numbers B) : Relative.Unary (@Mark N R O B A) := by
  intro X Γ z h
  refine Relative.exL ?_
  intro Y Δ π m x u
  refine (Relative.Def.subset u (.const (omega_L _))).and (Relative.exL ?_)
  intro Z Θ ρ n y v
  exact (Relative.Def.subset v (.const (omega_L _))).and
    ((join_def s (u.comp n) v (h.comp (m.trans n))).and (early_def (u.comp n) v))

def selects (A : Numbers B) (_ z : Obj A) := L z ∧ Mark z

theorem selector_am (A : Numbers B) : Am (selects A) := by
  refine rel_am s ?_ ?_
  · intro X Γ i x _ b
    exact Defined.arithmetic s (Relative.Unary.pull (P:=Mark) (mark_def s A) b)
  intro X Γ i x _ b
  exact (mark_def s A b).congr fun y => (and_iff_right (b.inside y)).symm

theorem pre_iff (G : Code A) (e : G.val = selects A) (n : N) (U V : Real A) :
    Pre (universeOf A) G n U V ↔ Early (unbox A U) (unbox A V) := by
  constructor
  · rintro ⟨W,k,h⟩
    change G.val (num A n) (unbox A W) at h
    rw [e] at h
    obtain ⟨_,x,l,r,y,m,p,f,t⟩ := h
    obtain ⟨X,rfl⟩ := r.name l
    obtain ⟨Y,rfl⟩ := p.name m
    obtain ⟨a,b⟩ := unique k ((join_iff X Y W).mpr f)
    rw [a,b]
    exact t
  intro p
  obtain ⟨W,k⟩ := join s U V
  refine ⟨W,k,?_⟩
  change G.val (num A n) (unbox A W)
  rw [e]
  exact ⟨W.property,_,U.property,subset _ _,_,V.property,subset _ _,(join_iff _ _ _).mp k,p⟩

theorem global (v : LocalEnv A) : (universeOf A).holds v globalOrder := by
  rw [read_global]
  let G : Code A := ⟨_,selector_am s A⟩
  have e := pre_iff s G rfl A.raw.zero
  refine ⟨A.raw.zero,G,?_,?_,?_,?_⟩
  · intro U; rw [e]; exact ir _
  · intro U V
    rw [e,e]
    refine Or.imp_left ?_ (total U.property V.property)
    exact fun h i => Iff.of_eq (congrFun ((obj_ext _).mp h) i)
  · intro U V W; rw [e,e,e]; exact trans
  rintro E ⟨U,h⟩
  obtain ⟨x,l,r,p,k⟩ := least s E.property.wide (num A A.raw.zero)
    ⟨_,U.property,subset _ _,h⟩
  obtain ⟨W,rfl⟩ := r.name l
  refine ⟨W,p,?_⟩
  intro V h
  rw [e]
  exact k _ V.property (subset _ _) h

#print axioms global
end Choice

end Inner

end OneY.WeakTR.Source
