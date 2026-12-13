import OneYTruth.ACA.CertificateQuantifier
import OneYTruth.ACA.RawTrace

/-!
# Certifying arbitrary program relations

We work directly by induction on finite program texts. Neither a
uniform truth predicate nor a bounded interpreter axiom is needed.
-/
namespace OneY.PairPTO.ACA.Raw
open Nat.Partrec (Code)

private def Both (P : Pred) : Prop := Certified P ∧ Certified (fun R e => ¬ P R e)

namespace Both
variable {P Q : Pred} {f g : Func}

private theorem pr (p : PRPred P) : Both P := ⟨p.certified,p.neg.certified⟩

private theorem of_iff (p : Both P)
    (e : ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x : N), P R x ↔ Q R x) : Both Q :=
  ⟨Certified.of_iff p.1 e,Certified.of_iff p.2 fun R i => not_congr (e R i)⟩

private theorem pre (p : Both P) (p₁ : PR f) :
    Both (fun R e => P R (f R e)) := by
  obtain ⟨yes,no⟩ := p
  exact ⟨yes.pre p₁,no.pre p₁⟩

private theorem and (p : Both P) (q : Both Q) :
    Both (fun R e => P R e ∧ Q R e) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have neg : Certified (fun R e => ¬P R e ∨ ¬Q R e) :=
    b.or (Q := fun R e => ¬Q R e) d
  exact ⟨a.and c,neg.of_iff fun _ _ => by tauto⟩

private theorem imp (p : Both P) (q : Both Q) :
    Both (fun R e => P R e → Q R e) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have pos : Certified (fun R e => ¬P R e ∨ Q R e) := b.or c
  have neg : Certified (fun R e => P R e ∧ ¬Q R e) :=
    a.and (Q := fun R e => ¬Q R e) d
  exact ⟨pos.of_iff fun _ _ => by tauto,neg.of_iff fun _ _ => by tauto⟩

private theorem all (p : Both P) : Both (fun R e => ∀ i, P R (R.pair e i)) := by
  obtain ⟨a,b⟩ := p
  have neg : Certified (fun R e => ∃ i, ¬P R (R.pair e i)) := b.ex
  exact ⟨a.all,neg.of_iff fun _ _ => not_forall.symm⟩

private theorem ex (p : Both P) : Both (fun R e => ∃ i, P R (R.pair e i)) := by
  obtain ⟨a,b⟩ := p
  have neg : Certified (fun R e => ∀ i, ¬P R (R.pair e i)) := b.all
  exact ⟨a.ex,neg.of_iff fun _ _ => not_exists.symm⟩

private def Eval (c : Code) : Pred := fun R e => R.run c (R.left e) (R.right e)

private theorem useAt {c : Code} (b : Both (Eval c)) (x : PR f) (y : PR g) :
    Both (fun R e => R.run c (f R e) (g R e)) := by
  refine (b.pre (x.pair y)).of_iff ?_
  intro N l z W R e
  simp only [Eval,R.left_pair,R.right_pair]

variable {c d : Code}
private theorem pair (u : Both (Eval c)) (v : Both (Eval d)) :
    Both (Eval (.pair c d)) := by
  refine ((u.useAt PR.id.left PR.id.right.left).and
    (v.useAt PR.id.left PR.id.right.right)).of_iff ?_
  intro N l z W R e
  rw [Eval,R.pair_eq]
  constructor
  · exact fun ⟨a,b⟩ => ⟨_,_,a,b,(R.pair_unpair _).symm⟩
  · rintro ⟨x,y,f,g,h⟩
    rw [h,R.left_pair,R.right_pair]
    exact ⟨f,g⟩

private theorem comp (u : Both (Eval c)) (v : Both (Eval d)) :
    Both (Eval (.comp c d)) := by
  refine ((v.useAt PR.id.left.left PR.id.right).and
    (u.useAt PR.id.right PR.id.left.right)).ex.of_iff ?_
  intro N l z W R e
  simp only [Eval,R.comp_eq,R.left_pair,R.right_pair]

private theorem prec (u : Both (Eval c)) (v : Both (Eval d)) :
    Both (Eval (.prec c d)) := by
  have a := PR.id.left.left.left
  have n := PR.id.left.left.right
  have y := PR.id.left.right
  have z := PR.id.right
  have start := u.useAt a (z.pair PR.zero).lookup
  have last := pr ((z.pair n).lookup.eq y)
  have i := PR.id.right
  have zs := z.comp PR.id.left
  have step := v.useAt ((a.comp PR.id.left).pair (i.pair (zs.pair i).lookup))
    (zs.pair i.succ).lookup
  have cond := (pr (i.lt (n.comp PR.id.left))).imp step
  refine (start.and (last.and cond.all)).ex.of_iff ?_
  intro N l z W R e
  simp only [R.left_pair,R.right_pair,Eval]
  have h := R.rec_trace c d (R.left (R.left e)) (R.right (R.left e)) (R.right e)
  rw [R.pair_unpair] at h
  exact h.symm

private theorem search (u : Both (Eval c)) :
    Both (Eval (.rfind' c)) := by
  have a := PR.id.left.left
  have m := PR.id.left.right
  have y := PR.id.right
  have t := PR.id.right
  have z := u.useAt (a.pair y) PR.zero
  have r := u.useAt (((a.comp PR.id.left).pair t).comp PR.id.left) PR.id.right
  have nonzero := (r.and (pr (PR.id.right.eq PR.zero).neg)).ex
  have earlier := ((pr (t.lt (m.comp PR.id.left)).neg).imp
    ((pr (t.lt (y.comp PR.id.left))).imp nonzero)).all
  refine ((pr (y.lt m).neg).and (z.and earlier)).of_iff ?_
  intro N l z W R e
  simp only [R.left_pair,R.right_pair,Eval]
  have h := R.rfind_eq c (R.left (R.left e)) (R.right (R.left e)) (R.right e)
  rw [R.pair_unpair,R.less] at h
  exact h.symm

private theorem eval (c : Code) : Both (Eval c) := by
  induction c with
  | zero => exact (pr (PR.id.right.eq PR.zero)).of_iff fun R e => (R.zero_eq _ _).symm
  | succ => exact (pr (PR.id.right.eq PR.id.left.succ)).of_iff fun R e => (R.succ_eq _ _).symm
  | left => exact (pr (PR.id.right.eq PR.id.left.left)).of_iff fun R e => (R.left_eq _ _).symm
  | right => exact (pr (PR.id.right.eq PR.id.left.right)).of_iff fun R e => (R.right_eq _ _).symm
  | pair _ _ h k => exact h.pair k
  | comp _ _ h k => exact h.comp k
  | prec _ _ h k => exact h.prec k
  | rfind' _ h => exact h.search

end Both

theorem certified_relation (r : Nat) :
    Certified (fun {_} _ _ {W} R e => W r (R.left e) (R.right e)) ∧
    Certified (fun {_} _ _ {W} R e => ¬ W r (R.left e) (R.right e)) := by
  let c := Denumerable.ofNat Code r
  have b := (Both.eval c).useAt (PR.id.left.pair PR.id.right) PR.zero.succ
  refine Both.of_iff (Q := fun {_} _ _ {W} R e => W r (R.left e) (R.right e)) b ?_
  intro N l z W R e
  have h := R.test c (R.left e) (R.right e)
  rw [show indexOf c = r by simp [indexOf,c]] at h
  exact h.symm

end OneY.PairPTO.ACA.Raw
#print axioms OneY.PairPTO.ACA.Raw.certified_relation

