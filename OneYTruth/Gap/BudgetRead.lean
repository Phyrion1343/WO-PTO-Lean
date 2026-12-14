import OneYTruth.Gap.NameQueries
import OneYTruth.Gap.BoundedCalc

/-!
# The budget graph as a bounded background query

The only multiplication needed by the deficit test is left multiplication
by omega, twice. On the zero remainder the strip is a Cartesian product.
All existential graph and rank witnesses are quantified in the head.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
open PairLex
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {k : ℕ}
  {σ : ℕ → U} {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

theorem size_unique (M : Head.Model V) {w x y : U} (_p : Pairs V w)
    (l : Size V w x) (r : Size V w y) : x = y := by
  obtain ⟨_,u,d⟩ := l
  obtain ⟨_,v,e⟩ := r
  have inc : Initial V w w := ⟨fun _ a => a,fun _ _ _ b _ => b⟩
  apply Image.ext M
  intro z
  rw [d,e]
  exact exists_congr fun _ => ⟨inc.transfer u v,inc.transfer v u⟩

def Box (V : ℕ → U → U → Prop) (x o w : U) :=
  ∀ z, Mem V z w ↔ ∃ i, Mem V i x ∧ ∃ j, Mem V j o ∧ Graph.Pair V z i j

theorem box_iff (H : HeadData V) (x : O H) (s : Old V) :
    Box (part V) (obj H x) (obj H (omega H)) s ↔
      Strip H (omega H) x (cast H (zNum H)) s := by
  rw [cast_zNum]
  constructor
  · intro t z
    rw [t]
    constructor
    · rintro ⟨i,m,j,n,p⟩
      obtain ⟨a,l,rfl⟩ := (old_mem H _ _).mp m
      obtain ⟨b,u,rfl⟩ := (old_mem H _ _).mp n
      exact ⟨_,_,p,u,.inl l⟩
    rintro ⟨i,j,p,b,l|⟨_,l⟩⟩
    · exact ⟨_,(lt_iff H _ _).mp l,_,(lt_iff H _ _).mp b,p⟩
    exact ((zero_le H j).not_gt l).elim
  intro t z
  rw [t]
  constructor
  · rintro ⟨i,j,p,b,l|⟨_,l⟩⟩
    · exact ⟨_,(lt_iff H _ _).mp l,_,(lt_iff H _ _).mp b,p⟩
    exact ((zero_le H j).not_gt l).elim
  rintro ⟨i,m,j,n,p⟩
  obtain ⟨a,l,rfl⟩ := (old_mem H _ _).mp m
  obtain ⟨b,u,rfl⟩ := (old_mem H _ _).mp n
  exact ⟨_,_,p,u,.inl l⟩

def SizeOf (V : ℕ → U → U → Prop) (x o y : U) := ∃ w, Box V x o w ∧ Size V w y

theorem size_iff (H : HeadData V) (x y : O H) :
    SizeOf (part V) (obj H x) (obj H (omega H)) (obj H y) ↔ split H x (zNum H) = y := by
  obtain ⟨s,h,p⟩ := (stripSize H (omega H) x (cast H (zNum H))
    (num_lt_omega H (zNum H))).choose_spec
  have b := (box_iff H _ _).mpr h
  constructor
  · rintro ⟨t,d,m⟩
    obtain rfl := Image.ext H.model fun z => (b z).trans (d z).symm
    exact obj_inj H (size_unique H.model (h.pairs H) p m)
  rintro rfl
  exact ⟨s,b,p⟩

def box : Formula :=
  .all 0 (iffF (bel 0 6) (bounded 8 2 (bounded 9 3 (Graph.pair 0 8 9))))

def edgesForm : Formula := .all 8 (.all 9 (iffF (Graph.entry 7 8 9)
  (.and (bel 8 6) (.and (bel 9 6) (order.form 6 8 9)))))

def sizeForm : Formula := .ex 6 (.and box (.ex 7 (.and edgesForm
  (.all 5 (iffF (bel 5 4) (.ex 0 (SetRank.value 5)))))))

theorem box_matrix : Matrix false box := Val.all_matrix _
  (Val.iff_matrix (.mem _ _) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (Pure.pair_matrix _ _ _))))

theorem edge_matrix : Matrix false edgesForm := Val.all_matrix _ (Val.all_matrix _
  (Val.iff_matrix (Pure.entry_matrix _ _ _) (.both (.mem _ _) (.both (.mem _ _)
    (order.small _ _ _)))))

theorem size_matrix : Matrix false sizeForm :=
  .exists' _ rfl (.both box_matrix (.exists' _ rfl (.both edge_matrix
    (Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.exists' _ rfl (SetRank.value_matrix _)))))))

theorem box_real : box.Real V D σ ζ ↔ Box V (σ 2) (σ 3) (σ 6) := by
  simp (disch := decide) only [box,Box,real_all,real_iffF,bounded,bel,Real,Mem,Graph.pair_real,
    update_self,update_of_ne]

theorem edge_real : edgesForm.Real V D σ ζ ↔ Edges V (σ 6) (σ 7) := by
  simp (disch := decide) only [edgesForm,Edges,real_all,real_iffF,Graph.entry_real,
    order.read,bel,Real,Mem,update_self,update_of_ne]
  rfl

theorem size_real : sizeForm.Real V D σ ζ ↔ SizeOf V (σ 2) (σ 3) (σ 4) := by
  simp (disch := decide) only [sizeForm,SizeOf,Size,Real,box_real,edge_real,real_all,
    real_iffF,bel,Mem,SetRank.value_real,update_self,update_of_ne]

variable {x y : X → O H}

theorem split_def (h : Term Γ (fun u => digit H (x u))) (g : Term Γ (fun u => digit H (y u))) :
    Def V Γ (fun u => split H (x u) (zNum H) = y u) := by
  let e := fun i u => if i = 2 then obj H (x u) else
    if i = 3 then obj H (omega H) else obj H (y u)
  have t (i) : Term Γ (fun u => (e i u).val) := by
    by_cases b : i = 2
    · subst i; exact h
    by_cases a : i = 3
    · subst i; exact Term.const _
    simp only [e,if_neg a,if_neg b]
    exact g
  exact (Def.head H size_matrix e t).congr fun u =>
    (size_real (σ := fun i => e i u)).trans (size_iff H _ _)

theorem next_iff (H : HeadData V) (x y : O H) :
    Check.Succ (part V) (obj H x) (obj H y) ↔ next H x = y := by
  constructor
  · intro t
    exact obj_inj H (Image.ext H.model fun z => (succ H x z).trans (t z).symm)
  rintro rfl
  exact succ H _

theorem next_def (h : Term Γ (fun u => digit H (x u))) (g : Term Γ (fun u => digit H (y u))) :
    Def V Γ (fun u => next H (x u) = y u) := by
  let e := fun i u => if i = 0 then obj H (x u) else obj H (y u)
  have t (i) : Term Γ (fun u => (e i u).val) := by
    by_cases b : i = 0
    · subst i; exact h
    simp only [e,if_neg b]; exact g
  exact (Def.head H (Val.succ_matrix 0 1) e t).congr fun u =>
    (Check.succ_real (σ := fun i => e i u) 0 1).trans (next_iff H _ _)

abbrev Point (H : HeadData V) (Γ : Set (X → U)) (x : X → O H) :=
  BoundedDef.Eval V Γ (digit H) x

theorem Point.of_digit (h : Term Γ (fun u => digit H (x u))) : Point H Γ x :=
  BoundedDef.Eval.of_term (fun _ _ e => obj_inj H (Subtype.ext e)) h

theorem Point.split (h : Point H Γ x) : Point H Γ (fun u => HeadClock.split H (x u) (zNum H)) :=
  (h.fst (digit H)).bind (digit_bound H) (S := fun z =>
    HeadClock.split H z.2 (zNum H) = z.1.2)
    (split_def (Term.snd _ _) ((Term.snd _ _).fst _))

theorem Point.next (h : Point H Γ x) : Point H Γ (fun u => HeadClock.next H (x u)) :=
  (h.fst (digit H)).bind (digit_bound H) (S := fun z => HeadClock.next H z.2 = z.1.2)
    (next_def (Term.snd _ _) ((Term.snd _ _).fst _))

theorem finish_last (h : Term Γ (fun u => digit H (x u))) :
    Point H Γ (fun u => refineAt H (next H (x u)) (zNum H) (zNum H)) :=
  (Point.of_digit h).next.split.split

#print axioms size_real
#print axioms finish_last
end OmegaY.PTO.Gap.Thin.HeadClock
