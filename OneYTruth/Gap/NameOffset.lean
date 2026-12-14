import OneYTruth.Gap.NameScan

/-!
# An arbitrary internal finite shift in the first coordinate

The initial segments of each disjoint sum are computed by its
actual collapse. In particular the sum of two internal naturals
is an internal natural, by a least bounded counterexample.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function PairLex
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {k : ℕ} {σ : ℕ → U} {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

theorem add_cut (H : HeadData V) (x y z : O H) :
    z < add H x y ↔ z < x ∨ ∃ u, u < y ∧ z = add H x u := by
  obtain ⟨r,e,t⟩ := add_spec H x y
  have d := spec H x y
  constructor
  · intro l
    obtain ⟨a,h⟩ := (t _).mp ((lt_iff H _ _).mp l)
    have uniq {b} (q : SetRank.Value (part V) (sumSet H x y) r a b) := SetRank.unique H.model (minima H.model d.pairs e) h q
    rcases (d.spec _).mp h.mem with ⟨i,m,p⟩|⟨i,m,p⟩
    · exact .inl ((lt_iff H _ _).mpr ((uniq (d.first H.model e p m)).symm ▸ m))
    obtain ⟨u,b,rfl⟩ := (old_mem H _ _).mp m
    have j : PairLex.Segment (part V) (sumSet H x u) (sumSet H x y) a := by
      refine ⟨h.mem,fun v => ?_⟩
      rw [(spec H x u).spec,d.spec]
      constructor
      · rintro (⟨i,q,t⟩|⟨i,q,t⟩)
        · exact ⟨.inl ⟨_,q,t⟩,(PairLex.lt t p).mpr (.inl d.lt)⟩
        · exact ⟨.inr ⟨_,d.hi.1 _ m _ q,t⟩,(PairLex.lt t p).mpr (.inr ⟨rfl,q⟩)⟩
      rintro ⟨s|⟨i,_,t⟩,v⟩
      · exact .inl s
      exact .inr ⟨i,((PairLex.lt t p).mp v |>.resolve_left (irr H.model _)).2,t⟩
    exact .inr ⟨u,b,obj_inj H (uniq (j.value H.model d.pairs e (add_spec H _ _)))⟩
  rintro (l|⟨u,b,rfl⟩)
  · exact l.trans_le (grows H _ _)
  exact strict H x b

def tagged : Formula :=
  .all 0 (iffF (bel 0 6) (alt (bounded 8 2 (Graph.pair 0 10 8))
    (bounded 8 3 (Graph.pair 0 11 8))))

def sumForm : Formula := .ex 6 (.and tagged (.ex 7 (.and edgesForm
  (.all 5 (iffF (bel 5 4) (.ex 0 (SetRank.value 5)))))))

theorem sum_matrix : Matrix false sumForm :=
  .exists' _ rfl (.both (Val.all_matrix _ (Val.iff_matrix (.mem _ _)
      (Val.alt_matrix (.bd _ _ (by decide) (Val.pair_matrix _ _ _))
        (.bd _ _ (by decide) (Val.pair_matrix _ _ _)))))
    (.exists' _ rfl (.both edge_matrix (Val.all_matrix _
      (Val.iff_matrix (.mem _ _) (.exists' _ rfl (SetRank.value_matrix _)))))))

theorem sum_real : sumForm.Real V D σ ζ ↔ ∃ w,
    (∀ z, Mem V z w ↔ (∃ i, Mem V i (σ 2) ∧ Graph.Pair V z (σ 10) i) ∨
      (∃ j, Mem V j (σ 3) ∧ Graph.Pair V z (σ 11) j)) ∧ Size V w (σ 4) := by
  simp (disch := decide) only [sumForm,Real,tagged,real_all,real_iffF,bel,Mem,real_alt,
    bounded,Graph.pair_real,Size,edge_real,SetRank.value_real,update_self,update_of_ne]

theorem add_def {x y z : X → O H}
    (p : Term Γ (fun u => digit H (x u))) (q : Term Γ (fun u => digit H (y u)))
    (r : Term Γ (fun u => digit H (z u))) :
    Def V Γ (fun u => add H (x u) (y u) = z u) := by
  let e (i : ℕ) (u : X) := obj H (if i = 2 then x u else if i = 3 then y u else
      if i = 4 then z u else if i = 10 then zero H else next H (zero H))
  have t (i) : Term Γ (fun u => (e i u).val) := by
    by_cases b : i = 2
    · subst i; exact p
    by_cases a : i = 3
    · subst i; exact q
    by_cases l : i = 4
    · subst i; exact r
    simp only [e,if_neg a,if_neg b,if_neg l]
    exact Term.const _
  refine (Def.head H sum_matrix e t).congr fun u => sum_real.trans ?_
  constructor
  · rintro ⟨s,h,m⟩
    have f := spec H (x u) (y u)
    have eq : s = sumSet H (x u) (y u) := Image.ext H.model fun i =>
      (h i).trans (f.spec i).symm
    subst s
    exact obj_inj H (size_unique H.model f.pairs (add_spec H _ _) m)
  rintro f
  exact ⟨_,(spec H (x u) (y u)).spec,show Size _ _ (obj H (z u)) from f ▸ add_spec H (x u) (y u)⟩

theorem add_fin (H : HeadData V) (x : O H) (h : x < omega H) (i : Num V) :
    add H x (cast H i) < omega H := by
  have d : Def V {fun i : Num V => i.val} (fun n => ¬add H x (cast H n) < omega H) := by
    let γ := ({fun i : Num V => i.val} : Set (Num V → U))
    have e : Point H γ (fun n => add H x (cast H n)) := add_def (Γ := up γ (digit H)) (x := fun _ => x)
      (y := fun z => cast H z.1) (z := Prod.snd) (Term.const _)
      ((show Term γ (fun n => n.val) from .inl rfl).fst _) (Term.snd _ _)
    exact (e.bind (digit_bound H) (S := fun z => z.2 < omega H)
      (Def.mem (Term.snd _ _) (Term.const _))).neg
  by_contra ne
  obtain ⟨j,n,m⟩ := choose_min H (BoundedDef.numbers H) d ⟨i,ne⟩
  rcases Val.Bounded.decompose H ((H.numbers _).mp j.property) with zero'|⟨u,b,s⟩
  · apply n
    by_contra! l
    have t := (add_cut H x (cast H j) x).mp (h.trans_le l)
    exact (t.resolve_left (lt_irrefl _)).elim fun y v => zero' (digit H y) v.1
  let v : Num V := ⟨u,(H.numbers _).mpr ((omega_ord H).1 _ ((H.numbers _).mp j.property) _ b)⟩
  obtain ⟨y,l,p⟩ := bumps H (not_not.mp (m v b))
  apply n
  by_contra! e
  rcases (add_cut H x (cast H j) y).mp (p.trans_le e) with t|⟨w,o,rfl⟩
  · exact (grows H x _).not_gt (l.trans t)
  have g : w ≤ cast H v := by
    rcases (s (digit H w)).mp o with t|t
    · exact le_of_lt (show w < cast H v from t)
    exact le_of_eq (obj_inj H (Subtype.ext t))
  exact ((strict H x).monotone g).not_gt l

noncomputable def offset (H : HeadData V) (u v : Num V) : Num V :=
  ⟨digit H (add H (cast H u) (cast H v)),
    (H.numbers _).mpr (add_fin H _ (num_lt_omega H u) v)⟩

theorem offset_cast (H : HeadData V) (u v : Num V) :
    cast H (offset H u v) = add H (cast H u) (cast H v) :=
  obj_inj H rfl

theorem offset_def {i : X → Num V} (a : Num V) (t : Term Γ (fun x => (i x).val)) :
    Calc H Γ (fun x => offset H a (i x)) := by
  have h := add_def (H := H) (Γ := up Γ BoundedDef.nat) (x := fun _ => cast H a)
    (y := fun z : X × Num V => cast H (i z.1)) (z := fun z => cast H z.2)
    (Term.const _) (t.fst BoundedDef.nat) (Term.snd Γ BoundedDef.nat)
  apply h.congr
  intro z
  rw [← offset_cast]
  letI := numOrder H
  exact (cast_strict H).injective.eq_iff

#print axioms add_fin
#print axioms offset_def
#print axioms add_cut
#print axioms add_def
end OmegaY.PTO.Gap.Thin.HeadClock
