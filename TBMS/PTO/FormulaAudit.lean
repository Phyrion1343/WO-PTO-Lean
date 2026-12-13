import TBMS.PTO.FormulaRaw

namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second Formula Function Raw
variable {L E Q : Nat → Prop}

def setOfRel (R : Nat → Nat → Prop) (i : Nat) := R i.unpair.1 i.unpair.2

theorem decode_rel (R : Nat → Nat → Prop) : decode standard (setOfRel R) = R := by
  funext i j
  rw [propext (decode_eq standardModel _ _ _)]
  change setOfRel R (Nat.pair i j) = _
  simp [setOfRel]

theorem of_law (h : Matrix.Laws (std L E Q)) :
    Nonempty (Static (decode standard Q) (decode standard L)) := by
  obtain ⟨p,u,lt,init⟩ := h.seed
  refine ⟨⟨Matrix.R (std L E Q),p,u,lt,fun {_ _ _} a => h.shape _ _ _ a,
    fun {_ _ _ _} a l => h.weaken _ _ _ _ l a,fun {_ _ _ _} a b => h.path _ _ _ _ a b,init,?_⟩⟩
  intro n f c θ b qs inc l e
  obtain ⟨v,rfl⟩ := vec_surj f
  let m := qs.sup id + 1
  have bound (i : Nat) (hi : i ∈ qs) : language standard L E Q 2 i m := by
    rw [num_order]
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)
  have cn : language standard L E Q 2 c.val n := by rw [num_order]; exact c.isLt
  obtain ⟨g,mn,fix,low',inner,outer⟩ := h.reflect n c.val m θ b v (entry v c.val) cn rfl
    ((increasing _ _).mpr inc) ((low _ _ _).mpr l) e
  rw [num_order] at fix
  refine ⟨vec n g,(increasing _ _).mp mn,(low _ _ _).mp low',
    fun i ic => fix i.val ic,?_,?_⟩
  · exact fun i hi x y => inner i x.val y.val (bound i hi)
      (by rw [num_order]; exact x.isLt) (by rw [num_order]; exact y.isLt)
  · exact fun i hi h x => outer i x.val (bound i hi) (by rw [num_order]; exact x.isLt) h

def Towers : Nat → (Nat → Nat → Prop) → Prop
  | 0, _ => True
  | d+1, L => ∃ R, IsWellOrder Nat R ∧ Nonempty (Static L R) ∧ Towers d R

theorem universal {R : Nat → Nat → Prop} :
    Induct (fun _ => True) R ↔ WellFounded R := by
  constructor
  · exact fun h => ⟨h (Acc R) trivial (fun a ih => Acc.intro _ ih)⟩
  · exact fun w q _ step i => w.induction i step

def edgeIndex (r : Nat → Nat → Nat → Prop) (i j : Nat) := r i j.unpair.1 j.unpair.2

theorem layer {R : Nat → Nat → Prop} (T : Static (decode standard Q) R)
    (o : IsStrictTotalOrder Nat R) (ρ : Nat → Nat) :
    body.Real (language standard (setOfRel R) (setOfRel (edgeIndex T.edge)) Q) (fun _ => False) ρ := by
  apply (Matrix.real_body (std _ _ _) _).mpr
  have eq := decode_rel R
  generalize e : setOfRel R = L
  rw [e] at eq
  subst R
  apply law_of_static T o
  intro i x y
  change decode standard (setOfRel (edgeIndex _)) _ (Nat.pair x y) ↔ _
  simp [decode_rel,edgeIndex]

theorem audit (ρ : Nat → Nat) (d : Nat) :
    Chain standard (fun _ => True) ρ d Q ↔ Towers d (decode standard Q) := by
  induction d generalizing Q with
  | zero => rfl
  | succ d ih =>
    rw [Chain,Towers]
    constructor
    · rintro ⟨L,_,E,_,b,ind,tail⟩
      have h := (Matrix.real_body (std L E Q) _).mp b
      let strict : IsStrictTotalOrder Nat (decode standard L) :=
        {irrefl := h.irrefl, trans := h.trans,
         trichotomous := fun x y l u => ((h.total x y).resolve_left l).resolve_right u}
      letI := strict
      exact ⟨_,{wf := universal.mp ind,trichotomous := strict.trichotomous},of_law h,(ih (Q:=L)).mp tail⟩
    · rintro ⟨R,o,⟨T⟩,tail⟩
      letI := o
      refine ⟨_,trivial,_,trivial,layer T inferInstance ρ,?_,?_⟩
      · rw [decode_rel,universal]; exact o.wf
      · rwa [ih,decode_rel]

theorem scheme_audit (ρ : Nat → Nat) (η : Nat → Nat → Prop) (d : Nat) :
    (scheme d).Real standard (fun _ => True) ρ η ↔ Towers (d+1) (· < ·) := by
  rw [real_scheme,standard_less]
  constructor
  · rintro ⟨Q,_,e,h⟩
    rw [← e]; exact (audit ρ _).mp h
  · intro h
    refine ⟨setOfRel (· < ·),trivial,decode_rel _,?_⟩
    rwa [audit,decode_rel]

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.scheme_audit
