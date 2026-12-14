import OneYTruth.Gap.NameHead
import OneYTruth.Gap.PacketGrid

/-!
# Embedding address words in the certified ordinal power

Each multiplication chart gives the rank of a digit and a tail rank.
The embedding is a bounded relation in the source. No assumptions
about well-foundedness of the target ordinals are needed.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {m : ℕ}
  {u v w : X → W} {C : Coding H T} {a b : W}

namespace Coding.Computed

theorem pair (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => Graph.Pair T (u x) (v x) (w x)) :=
  (three (Val.pair_matrix 0 1 2) u' v' w').congr fun _ => Graph.pair_real 0 1 2

theorem row (g : W) (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => Thin.Index.Row T g (u x) (v x) (w x)) := by
  have e := ex (C := C)
    (P := fun x p => Graph.Pair T p (u x) (v x) ∧ Graph.Entry T g p (w x))
    (((new C Γ).pair (u'.fst _) (v'.fst _)).and ((const C _).entry (new C Γ) (w'.fst _)))
  refine e.congr fun _ => ?_
  exact ⟨fun ⟨p,h,q,t,r⟩ => ⟨q,t,p,h,r⟩,fun ⟨q,t,p,h,r⟩ => ⟨p,h,q,t,r⟩⟩

end Coding.Computed

structure Digits (C : Coding H T) (a : W) where
  val : O H → W
  inside : ∀ i, Mem T (val i) a
  lt : ∀ {i j}, i < j → Mem T (val i) (val j)
  query : ∀ {X : Type} {Γ : Set (X → U)} (i : X → O H),
    Term Γ (fun x => digit H (i x)) → C.Computed Γ (fun x => val (i x))

structure Words (C : Coding H T) (m : ℕ) (b : W) where
  rank : (Fin m → O H) → W → Prop
  full : ∀ i, ∃ z, Mem T z b ∧ rank i z
  strict : ∀ {i j x y}, toLex i < toLex j → rank i x → rank j y → Mem T x y
  query : ∀ {X : Type} {Γ : Set (X → U)} (i : X → Fin m → O H) (u : X → W),
    (∀ j, Term Γ (fun x => digit H (i x j))) → C.Computed Γ u →
      Def V Γ (fun x => rank (i x) (u x))

theorem Digits.words (D : Digits C a) (p : Thin.Index.Power T m a b) :
    Nonempty (Words C m b) := by
  induction m generalizing b with
  | zero =>
    obtain ⟨_,z,_,e⟩ := p
    exact ⟨⟨fun _ x => x = z,fun _ => ⟨z,(e z).mpr (.inl rfl),rfl⟩,
      fun ⟨j,_⟩ => Fin.elim0 j,fun _ _ _ t => t.eq (.const _ _)⟩⟩
  | succ m ih =>
    obtain ⟨l,h,mul⟩ := p
    obtain ⟨F⟩ := ih h
    obtain ⟨B⟩ := PacketTower.chart mul
    let R (i : Fin (m+1) → O H) (z : W) :=
      ∃ u, F.rank (Fin.tail i) u ∧ Thin.Index.Row T B.graph (D.val (i 0)) u z
    refine ⟨⟨R,?_,?_,?_⟩⟩
    · intro i
      obtain ⟨u,t,q⟩ := F.full (Fin.tail i)
      obtain ⟨z,r⟩ := B.total _ _ ⟨D.inside (i 0),t⟩
      exact ⟨z,(B.clean.typed r).2,u,q,r⟩
    · rintro i j x y ⟨d,eq,lt⟩ ⟨u,s,e⟩ ⟨v,t,f⟩
      apply (B.cmp _ _ _ e _ _ _ f).2.mpr
      cases d using Fin.cases with
      | zero => exact .inl (D.lt lt)
      | succ d =>
        exact .inr ⟨congrArg D.val (eq 0 (Fin.succ_pos d)),
          F.strict ⟨d,fun k l => eq k.succ (Fin.succ_lt_succ_iff.mpr l),lt⟩ s t⟩
    · intro Y Δ i z es q
      exact Coding.Computed.ex (C := C) (P := fun x u =>
          F.rank (Fin.tail (i x)) u ∧ Thin.Index.Row T B.graph (D.val (i x 0)) u (z x))
        ((F.query (fun y => Fin.tail (i y.1)) _ (fun j => (es j.succ).fst _)
          (.new C Δ)).and (Coding.Computed.row _ ((D.query _ (es 0)).fst _)
            (.new C Δ) (q.fst _)))

#print axioms Digits.words
end OmegaY.PTO.Gap.Thin.HeadClock
