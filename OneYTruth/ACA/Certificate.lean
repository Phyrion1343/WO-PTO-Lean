import OneYTruth.ACA.RawInstance
import OneYTruth.ACA.RawKB

/-! Finite checks for arithmetical assertions. A single stream provides
all witnesses for all assignments on the standard numbers. The converse
only needs arbitrarily long successful prefixes of a fixed stream, over
an arbitrary, possibly nonstandard, number domain. -/
namespace OneY.PairPTO.ACA.Raw
open scoped Classical
open RawModel
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}

def Matches (read : Func) (R : RawModel W) (g : N → N) (x k : N) :=
  ∀ i, i < k → read R (R.right (digit R x i)) = g i

def Often (read : Func) (R : RawModel W) (g : N → N) (p : N → Prop) :=
  ∀ k, ∃ x, k ≤ len R x ∧ Matches read R g x k ∧ p x

theorem Often.mono {read : Func} {R : RawModel W} {g : N → N} {p q : N → Prop}
    (h : Often read R g p) (f : ∀ x, p x → q x) : Often read R g q := by
  intro k
  obtain ⟨x,b,m,v⟩ := h k
  exact ⟨x,b,m,f x v⟩

theorem Often.split {read : Func} {R : RawModel W} {g : N → N} {p q : N → Prop}
    (h : Often read R g (fun x => p x ∨ q x)) :
    Often read R g p ∨ Often read R g q := by
  by_cases a : Often read R g p
  · exact .inl a
  right
  unfold Often at a
  push Not at a
  obtain ⟨i,u⟩ := a
  intro k
  obtain ⟨x,b,m,v⟩ := h (max i k)
  exact ⟨x,(le_max_right _ _).trans b,fun j l => m j (l.trans_le (le_max_right _ _)),
    v.resolve_left (u x ((le_max_left _ _).trans b)
      (fun j l => m j (l.trans_le (le_max_left _ _))))⟩

/-- The input of the bounded check is the pair of node and parameter.
The reader is varied to reserve independent coordinates of a stream. -/
def Certified (P : Pred) : Prop :=
  ∀ ⦃read : Func⦄, PR read → ∃ Q : Pred, PRPred Q ∧
    (∃ g : Nat → Nat, ∀ x e,
      Matches read RawModel.standardModel g x (len RawModel.standardModel x) →
      P RawModel.standardModel e → Q RawModel.standardModel (RawModel.standardModel.pair x e)) ∧
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
      (g : N → N) (e : N),
      Often read R g (fun x => Q R (R.pair x e)) → P R e

variable {P Q : Pred} {f : Func}

theorem PRPred.certified (a : PRPred P) : Certified P := by
  intro read _
  refine ⟨_,a.pre PR.id.right,⟨fun _ => 0,?_⟩,?_⟩
  · intro x e _ h
    rwa [RawModel.standardModel.right_pair]
  · intro N l z W R g e h
    obtain ⟨x,_,_,k⟩ := h 0
    rwa [R.right_pair] at k

theorem Certified.of_iff (p : Certified P)
    (e : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x : N), P R x ↔ Q R x) : Certified Q := by
  have eq : @P = @Q := by
    funext N l z W R x
    exact propext (e R x)
  rwa [← eq]

theorem Certified.pre (p : Certified P) (a : PR f) :
    Certified (fun R e => P R (f R e)) := by
  intro read h
  obtain ⟨B,b,⟨g,u⟩,t⟩ := p h
  refine ⟨_,b.pre (PR.id.left.pair (a.comp PR.id.right)),⟨g,?_⟩,?_⟩
  · intro x e m y
    simp only [RawModel.standardModel.left_pair,RawModel.standardModel.right_pair]
    exact u x _ m y
  · intro N l z W R g e r
    simp only [R.left_pair,R.right_pair] at r
    exact t R g _ r

theorem Certified.and (p : Certified P) (q : Certified Q) :
    Certified (fun R i => P R i ∧ Q R i) := by
  intro read h
  obtain ⟨B,b,⟨g,u⟩,t⟩ := p h.left
  obtain ⟨C,c,⟨d,v⟩,s⟩ := q h.right
  refine ⟨_,b.and c,⟨fun i => RawModel.standardModel.pair (g i) (d i),?_⟩,?_⟩
  · intro x e m y
    refine ⟨u x e (fun i l => ?_) y.1, v x e (fun i l => ?_) y.2⟩
    · exact (congrArg RawModel.standardModel.left (m i l)).trans (RawModel.standardModel.left_pair _ _)
    · exact (congrArg RawModel.standardModel.right (m i l)).trans (RawModel.standardModel.right_pair _ _)
  · intro N l z W R a e r
    refine ⟨t R (fun i => R.left (a i)) e ?_,s R (fun i => R.right (a i)) e ?_⟩
    · intro k
      obtain ⟨x,bx,m,j,_⟩ := r k
      exact ⟨x,bx,fun i l => congrArg R.left (m i l),j⟩
    · intro k
      obtain ⟨x,bx,m,_,j⟩ := r k
      exact ⟨x,bx,fun i l => congrArg R.right (m i l),j⟩

theorem Certified.or (p : Certified P) (q : Certified Q) :
    Certified (fun R i => P R i ∨ Q R i) := by
  intro read h
  obtain ⟨B,b,⟨g,u⟩,t⟩ := p h.left
  obtain ⟨C,c,⟨d,v⟩,s⟩ := q h.right
  refine ⟨_,b.or c,⟨fun i => RawModel.standardModel.pair (g i) (d i),?_⟩,?_⟩
  · intro x e m y
    refine y.imp (u x e (fun i l => ?_)) (v x e (fun i l => ?_))
    · exact (congrArg RawModel.standardModel.left (m i l)).trans (RawModel.standardModel.left_pair _ _)
    · exact (congrArg RawModel.standardModel.right (m i l)).trans (RawModel.standardModel.right_pair _ _)
  · intro N l z W R a e r
    rcases r.split with r'|r'
    · left
      apply t R (fun i => R.left (a i))
      intro k
      obtain ⟨x,bx,m,j⟩ := r' k
      exact ⟨x,bx,fun i l => congrArg R.left (m i l),j⟩
    · right
      apply s R (fun i => R.right (a i))
      intro k
      obtain ⟨x,bx,m,j⟩ := r' k
      exact ⟨x,bx,fun i l => congrArg R.right (m i l),j⟩

end OneY.PairPTO.ACA.Raw
