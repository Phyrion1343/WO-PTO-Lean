import OneYTruth.ACA.GeoTransfer

/-! The binary function symbols of arithmetic are reconstructed from the
two unary unpairing graphs, together with unary operations on pairs. -/
namespace OneY.PairPTO.ACA.Transfer
open Fml

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}

/-- A pairing symbol represented in the language by the two unpairing graphs. -/
structure PairGraph (W : Nat → N → N → Prop) (l r : Nat) where
  pair : N → N → N
  left : N → N
  right : N → N
  fst : ∀ x y, left (pair x y) = x
  snd : ∀ x y, right (pair x y) = y
  inv : ∀ z, pair (left z) (right z) = z
  L : W l = fun a b => left a = b
  R : W r = fun a b => right a = b

namespace PairGraph
variable {l r : Nat}

def nat (v : V l = fun a b => a.unpair.1 = b)
    (w : V r = fun a b => a.unpair.2 = b) : PairGraph V l r where
  pair := Nat.pair
  left x := x.unpair.1
  right x := x.unpair.2
  fst i j := by simp
  snd i j := by simp
  inv := Nat.pair_unpair
  L := v
  R := w

theorem graph (G : PairGraph W l r) (x y z : N) :
    G.pair x y = z ↔ W l z x ∧ W r z y := by
  rw [G.L,G.R]
  constructor
  · rintro rfl; exact ⟨G.fst _ _,G.snd _ _⟩
  · rintro ⟨e,h⟩
    rw [← e,← h,G.inv]

theorem def_pair [Nonempty N] (G : PairGraph W l r) : DefFn₂ W P G.pair :=
  fun i j k => ((Definable₂.rel W P l k i).and (Definable₂.rel W P r k j)).of_eq
    (fun _ => (G.graph _ _ _).symm)

theorem def_app [Nonempty N] (G : PairGraph W l r) {u} (d : DefFn W P u) :
    DefFn₂ W P (fun i j => u (G.pair i j)) := by
  intro i j k
  let t := i+j+k+1
  apply (((G.def_pair (P := P) i j t).and (d t k)).ex t).of_eq
  intro σ
  have a : i ≠ t := by unfold t; omega
  have b : j ≠ t := by unfold t; omega
  have c : k ≠ t := by unfold t; omega
  simp [a,b,c]

def app (l r u a b c t : Nat) : Fml :=
  .ex t (.and (.rel l t a) (.and (.rel r t b) (.rel u t c)))

theorem real_app (G : PairGraph W l r) {u : Nat} {op : N → N} (d : W u = fun x y => op x = y)
    (a b c t : Nat) (e : a ≠ t) (f : b ≠ t) (g : c ≠ t) (σ : Nat → N) :
    (app l r u a b c t).Real W P σ ↔ op (G.pair (σ a) (σ b)) = σ c := by
  simp only [app,Real,Function.update_self,Function.update_of_ne e,
    Function.update_of_ne f,Function.update_of_ne g,d,← and_assoc,← G.graph]
  simp

end PairGraph

variable [Nonempty N] (h : Transfer V W P)
include h

theorem pairing {l r : Nat} (v : V l = fun a b => a.unpair.1 = b)
    (w : V r = fun a b => a.unpair.2 = b) : Nonempty (PairGraph W l r) := by
  obtain ⟨L,e⟩ := h.function v
  obtain ⟨R,d⟩ := h.function w
  have total := h.truth (all' 0 (all' 1 (.ex 2 ((rel l 2 0).and (rel r 2 1)))))
    (by simp [all',Fml.Pure]) (by
      simp [real_all,Real,v,w]
      exact fun i j => ⟨Nat.pair i j,by simp⟩) (fun _ => Classical.arbitrary N)
  let same := fun i => Fml.ex 2 ((rel i 0 2).and (rel i 1 2))
  have inj := h.truth (all' 0 (all' 1 (arr ((same l).and (same r)) (.eq 0 1))))
    (by simp [all',same,arr,Fml.Pure]) (by
      simp [real_all,real_arr,same,Real,v,w]
      intro x y a b
      exact (Nat.pair_unpair x).symm.trans (by rw [← a,← b,Nat.pair_unpair])) (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,same,Real,e,d] at total inj
  choose pair hp using total
  exact ⟨pair,L,R,fun i j => (hp i j).1,fun i j => (hp i j).2,
    fun x => inj _ _ (hp _ _).1.symm (hp _ _).2.symm,e,d⟩

end OneY.PairPTO.ACA.Transfer
