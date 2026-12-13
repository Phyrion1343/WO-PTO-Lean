import OneYTruth.PairPTO.Rank
import Mathlib.Computability.Primrec.List

/-!
# Coded geometric rounds

A natural number names a list of preparations (last preparation first)
and a width to retain. Invalid codes and illegal operations are rejected.
Execution here acts on the original unbounded score functions. This
gives literal equality of the successor sets with the geometric rounds,
including all unobserved entries of those functions.
-/

namespace OneY.PairPTO.Scripts

abbrev Cmd := Nat × Nat × Nat × Nat
abbrev Program := List Cmd × Nat
abbrev State := Nat × Scores

def legal (s : Nat) (q : Cmd) (b : State) : Prop :=
  q.1 < q.2.1 ∧ q.2.1 < b.1 ∧ q.2.2.1 < s ∧ q.2.2.2 + 1 ≤ b.2 q.2.2.1 q.1 q.2.1

instance (s : Nat) (q : Cmd) (b : State) : Decidable (legal s q b) := by
  unfold legal
  infer_instance

def advance (q : Cmd) (b : State) : State :=
  (b.1 + (q.2.1 - q.1), Scores.copy b.2 q.1 q.2.1 q.2.2.1 q.2.2.2)

def fire (s : Nat) (q : Cmd) (z : Option State) : Option State :=
  z.bind fun b => if legal s q b then some (advance q b) else none

def run (s : Nat) (p : List Cmd) (z : Option State) : Option State :=
  p.foldr (fire s) z

def cut (m : Nat) (z : Option State) : Option State :=
  z.bind fun b => if m < b.1 then some (m,b.2) else none

def finish (s : Nat) (a : Nat) (z : Option State) : Option State :=
  (Encodable.decode (α := Program) a).bind fun p => cut p.2 (run s p.1 z)

def eval (s : Nat) (p : List Nat) (z : Option State) : Option State :=
  p.foldl (fun w a => finish s a w) z

variable {s n m : Nat} {D E : Scores} {e : Nat → Nat}

theorem run_none (s : Nat) (p : List Cmd) : run s p none = none := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change fire s q (run s p none) = none
    rw [ih]
    rfl

theorem finish_none (s a : Nat) : finish s a none = none := by
  unfold finish
  cases Encodable.decode (α := Program) a with
  | none => rfl
  | some p => simp [run_none, cut]

theorem eval_none (s : Nat) (p : List Nat) : eval s p none = none := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change eval s p (finish s a none) = none
    rw [finish_none,ih]

theorem run_sound {p : List Cmd}
    (h : run s p (some (n,D)) = some (m,E)) :
    ∃ e, Scores.Prepare s n D m E e := by
  induction p generalizing m E with
  | nil =>
    change some (n,D) = some (m,E) at h
    cases h
    exact ⟨_,.refl⟩
  | cons q p ih =>
    change fire s q (run s p (some (n,D))) = _ at h
    cases hp : run s p (some (n,D)) with
    | none => rw [hp] at h; contradiction
    | some b =>
      obtain ⟨a,F⟩ := b
      obtain ⟨e,g⟩ := ih hp
      rw [hp] at h
      simp only [fire, Option.bind_some] at h
      split at h
      · next ok =>
        obtain ⟨hcu,hu,hk,pay⟩ := ok
        unfold advance at h
        cases h
        exact ⟨_,.step g hcu hu hk pay⟩
      · contradiction

theorem run_complete (h : Scores.Prepare s n D m E e) :
    ∃ p, run s p (some (n,D)) = some (m,E) := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | @step m E e c u k j _ hcu hu hk pay ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨(c,u,k,j)::p,?_⟩
    change fire s (c,u,k,j) (run s p (some (n,D))) = _
    rw [hp]
    have leg : legal s (c,u,k,j) (m,E) := ⟨hcu,hu,hk,pay⟩
    simp only [fire,Option.bind_some,if_pos leg]
    rfl

theorem round_iff {a b : State} :
    R s a b ↔ ∃ i, finish s i (some b) = some a := by
  obtain ⟨n,D⟩ := b
  obtain ⟨m,E⟩ := a
  change Scores.Round s n D m E ↔ _
  constructor
  · rintro ⟨l,F,e,h,lt,rfl⟩
    obtain ⟨p,hp⟩ := run_complete h
    refine ⟨Encodable.encode (p,m),?_⟩
    simp only [finish,Encodable.encodek,Option.bind_some,hp,cut,if_pos lt]
  · rintro ⟨i,h⟩
    unfold finish at h
    cases hi : Encodable.decode (α := Program) i with
    | none => rw [hi] at h; contradiction
    | some p =>
      rw [hi] at h
      simp only [Option.bind_some] at h
      cases g : run s p.1 (some (n,D)) with
      | none => rw [g] at h; contradiction
      | some w =>
        obtain ⟨l,F⟩ := w
        obtain ⟨e,prep⟩ := run_sound g
        rw [g] at h
        simp only [cut,Option.bind_some] at h
        split at h
        · next lt => cases h; exact ⟨l,_,e,prep,lt,rfl⟩
        · contradiction

end OneY.PairPTO.Scripts
