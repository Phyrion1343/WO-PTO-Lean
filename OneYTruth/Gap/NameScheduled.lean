import OneYTruth.Gap.NameSchedule

/-! Equations at the three disjoint rows of the constructed solution. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {k : ℕ} {B : Base} {i j : Ix k B}
    {s t u v : Sym k B} {n m d : Number B} {a b f g : Obj B}


variable {R : History k B}

theorem zero_ne_one (B : Base) : zNum B.H ≠ one B :=
  fun e => (lt_one B).ne (congrArg (cast B.H) e)

theorem one_ne_two (B : Base) : one B ≠ two B :=
  fun e => (lt_two B).ne (congrArg (cast B.H) e)

theorem zero_ne_two (B : Base) : zNum B.H ≠ two B :=
  fun e => ((lt_one B).trans (lt_two B)).ne (congrArg (cast B.H) e)

namespace Solves
variable (h : Solves R)
include h

theorem truth (i : Ix k B) (n d : Number B) (f g : Obj B) :
    letI := numOrder B.H
    let J := prev R (time i (zNum B.H) d)
    value R i n d f g ↔ EvalBody B.H i n d f g (same J) (member J) (value J i) := by
  letI := numOrder B.H
  let J := prev R (time i (zNum B.H) d)
  refine (h _ _).trans ?_
  change ((zNum B.H = zNum B.H ∧ first J i d (syntaxKey B n f g)) ∨
    (zNum B.H = one B ∧ _) ∨ (zNum B.H = two B ∧ _)) ↔ _
  simp only [zero_ne_one,zero_ne_two,true_and,false_and,or_false,first,syntaxKey_eq,
    and_assoc]
  exact ⟨fun ⟨_,_,_,rfl,rfl,rfl,u⟩ => u,fun u => ⟨_,_,_,rfl,rfl,rfl,u⟩⟩

theorem children (s t : Sym k B) : child R s t ↔ assign R s t := by
  letI := numOrder B.H
  let J := prev R (time t.1 (one B) (zNum B.H))
  have e : value J t.1 = value R t.1 := by
    funext n d f g
    exact propext (and_iff_right (show time t.1 (zNum B.H) d <
      time t.1 (one B) (zNum B.H) from Prod.Lex.lt_iff.mpr (.inr ⟨rfl,
      Prod.Lex.lt_iff.mpr (.inl (lt_one B))⟩)))
  refine (h _ _).trans ?_
  change ((one B = zNum B.H ∧ _) ∨ (one B = one B ∧ second J t.1 (childKey s t.2)) ∨
      (one B = two B ∧ _)) ↔ _
  simp only [(zero_ne_one B).symm,one_ne_two,true_and,false_and,or_false,false_or,
    second,childKey_eq,and_assoc]
  have a : (∃ x y, x = s ∧ y = t.2 ∧ assign J x (t.1,y)) ↔ assign J s t :=
    ⟨fun ⟨_,_,rfl,rfl,p⟩ => p,fun p => ⟨_,_,rfl,rfl,p⟩⟩
  rw [a]
  unfold assign
  rw [e]

theorem old (l : child R s t) : s.1 < t.1 := by
  rcases (h.children s t).mp l with ⟨i,b,j,q,a,_⟩|⟨_,r,_⟩
  · rw [a,b]; exact base_lt B.H k q
  exact r

theorem early (i : O B.H) (x : Obj B) (s : Sym k B) :
    child R s (baseDigit B.H k i,x) ↔ ∃ j, j < i ∧ s.1 = baseDigit B.H k j ∧
      Mem (part B.V) (EarlyOut B.H j s.2) (EarlyOut B.H i x) := by
  rw [h.children]
  constructor
  · rintro (⟨j,e,r⟩|⟨l,_⟩)
    · obtain rfl := (base_lt B.H k).injective e
      exact r
    exact (l ⟨i,rfl⟩).elim
  exact fun r => .inl ⟨i,rfl,r⟩

theorem late (l : Late B.H i) (x : Obj B) (s : Sym k B) :
    child R s (i,x) ↔ LateChild B.H i (value R i) x s := by
  rw [h.children]
  exact ⟨fun a => a.elim (fun ⟨j,e,_⟩ => False.elim (l ⟨j,e⟩)) And.right,fun a => .inr ⟨l,a⟩⟩

theorem compares (s t : Sym k B) : same R s t ↔ compare R s t := by
  letI := numOrder B.H
  let m := max s.1 t.1
  let J := prev R (time m (two B) (zNum B.H))
  have c (y : Sym k B) (l : y.1 ≤ m) (x : Sym k B) : child J x y ↔ child R x y := by
    apply and_iff_right
    change time y.1 (one B) (zNum B.H) < time m (two B) (zNum B.H)
    rcases l.lt_or_eq with r|r
    · exact Prod.Lex.lt_iff.mpr (.inl r)
    exact Prod.Lex.lt_iff.mpr (.inr ⟨r,Prod.Lex.lt_iff.mpr (.inl (lt_two B))⟩)
  have eq (x y : Sym k B) (a : child R x s) (b : child R y t) : same J x y ↔ same R x y := by
    apply and_iff_right
    exact Prod.Lex.lt_iff.mpr (.inl (max_lt ((h.old a).trans_le (le_max_left _ _))
      ((h.old b).trans_le (le_max_right _ _))))
  refine (h _ _).trans ?_
  change ((two B = zNum B.H ∧ _) ∨ (two B = one B ∧ _) ∨
    (two B = two B ∧ third J (eqKey s t))) ↔ _
  simp only [(zero_ne_two B).symm,(one_ne_two B).symm,true_and,false_and,false_or,
    third,eqKey_eq,and_assoc]
  have a : (∃ x y, x = s ∧ y = t ∧ compare J x y) ↔ compare J s t :=
    ⟨fun ⟨_,_,rfl,rfl,p⟩ => p,fun p => ⟨_,_,rfl,rfl,p⟩⟩
  rw [a]
  simp only [compare,c s (le_max_left _ _),c t (le_max_right _ _)]
  exact and_congr
    (forall_congr' fun x => imp_congr_right fun a => exists_congr fun y => and_congr_right (eq x y a))
    (forall_congr' fun y => imp_congr_right fun b => exists_congr fun x =>
      and_congr_right fun a => eq x y a b)

noncomputable def table (h : Solves R) : Names.Table (Index B.H k) (Sym k B) where
  stage := Prod.fst
  child := child R
  old := h.old
  same := same R
  compare := h.compares

end Solves

end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
