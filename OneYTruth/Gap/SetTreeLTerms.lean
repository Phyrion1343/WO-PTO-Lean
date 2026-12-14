import OneYTruth.Gap.SetTreeCall

/-!
# Internally countable closure under requests
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


namespace Requests
variable {S : Obj A → Prop} {R : Obj A → Obj A → Prop} {l : Listing S}
  {i j x y z u v d t r c : Obj A}

theorem Act.mono {f g : Obj A} (h : ∀ i y, Graph.Entry (V A) f i y → Graph.Entry (V A) g i y)
    (s : Act l R f i z) : Act l R g i z := by
  rcases s with k|⟨_,_,_,_,a,b,c,d⟩|⟨_,a,b,_,c,d,e⟩
  · exact .inl k
  · exact .inr (.inl ⟨_,_,_,_,a,h _ _ b,h _ _ c,d⟩)
  exact .inr (.inr ⟨_,a,b,_,c,h _ _ d,e⟩)

theorem extend (a : L t) (h : ValidGraph l R t) (num : Nat i) (k : L z)
    (e : Act l R t i z) : Reads l R i z := by
  obtain ⟨g,u⟩ := adjoin t (pair i z)
  have w (i y) (v : Graph.Entry (V A) t i y) :=
    (adjoin_entry u _ _).mpr (.inl v)
  refine read_entry (a.add (((omega_L _).down num).pair k) u) ?_
    ((adjoin_entry u _ _).mpr (.inr ⟨rfl,rfl⟩))
  intro j y m
  rcases (adjoin_entry u _ _).mp m with p|⟨rfl,rfl⟩
  · exact ⟨(h _ _ p).1,(h _ _ p).2.mono w⟩
  exact ⟨num,e.mono w⟩

theorem merge (p : Reads l R i x) (q : Reads l R j y) :
    ∃ g, L g ∧ ValidGraph l R g ∧ Graph.Entry (V A) g i x ∧ Graph.Entry (V A) g j y := by
  obtain ⟨_,_,s,a,h,v⟩ := p
  obtain ⟨_,_,t,b,k,m⟩ := q
  obtain ⟨u,w,e⟩ := entries_union a b
  refine ⟨u,w,fun i z r => ?_,(e _ _).mpr (.inl v),(e _ _).mpr (.inr m)⟩
  rcases (e _ _).mp r with v|v
  · exact ⟨(h _ _ v).1,(h _ _ v).2.mono fun i z l => (e i z).mpr (.inl l)⟩
  exact ⟨(k _ _ v).1,(k _ _ v).2.mono fun i z l => (e i z).mpr (.inr l)⟩

def Hull (l : Listing S) (R : Obj A → Obj A → Prop) (x : Obj A) := ∃ i, Reads l R i x

theorem Hull.base (h : S x) : Hull l R x := by
  obtain ⟨i,p⟩ := (l.covers _).mp h
  obtain ⟨a,b⟩ := l.typed p
  obtain ⟨j,q⟩ := Triangle.bit (member_ord (omega_ord A) a) (.inl rfl)
  exact ⟨j,extend (t := tag₀ A) (num_L _ _) (fun _ _ k => (zero A _ (entry_iff.mp k)).elim)
    (q.finite a) b (.inl ⟨i,a,q,p⟩)⟩

theorem Hull.pair (a : Hull l R x) (b : Hull l R y) : Hull l R (SetTree.pair x y) := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  obtain ⟨r,n,w⟩ := fork_num p.num q.num
  obtain ⟨g,k,h,u,v⟩ := merge p q
  exact ⟨_,extend k h n (p.2.1.pair q.2.1) (.inr (.inl ⟨_,_,_,_,w,u,v,rfl⟩))⟩

theorem Hull.reply (r : Binary R) : Replies (Hull l R) R := by
  rintro x ⟨i,p⟩ h
  obtain ⟨j,a,c⟩ := tag_num p.num (.inr rfl)
  obtain ⟨_,v,g,k,b,t⟩ := p
  obtain ⟨y,s⟩ := select (R := R x) (fun u => r (Term.const v) u) h
  exact ⟨y,⟨_,extend k b a s.1 (.inr (.inr ⟨i,(b _ _ t).1,c,_,v,t,s⟩))⟩,s.2.1⟩

theorem stable_small {P : (Obj A → Prop) → Prop} (d : Stable P)
    (h : Small S) (w : ∀ i, S (num A i)) :
    ∃ M, Small M ∧ (∀ x, S x → M x) ∧ P M := by
  obtain ⟨l⟩ := h
  obtain ⟨R,t,k⟩ := d
  have b : Small (Hull l R) :=
    ⟨Reads l R,reads_def l t,fun {_ _} p => ⟨p.num,p.2.1⟩,
      fun {_ _ _} p q => single t _ _ _ p q,fun _ => Iff.rfl⟩
  have seed : Seed (Hull l R) :=
    ⟨fun p => b.inside p,fun i => Hull.base (w i),fun p q => p.pair q⟩
  exact ⟨_,b,fun _ h => Hull.base h,k _ seed (Hull.reply t)⟩

#print axioms stable_small
end Requests

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
