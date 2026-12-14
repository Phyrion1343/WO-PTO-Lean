import OneYTruth.Gap.PacketTower
import OneYTruth.Gap.BoundedSep

/-! Bounded induction in the ambient universe for predicates on
ordinal indices. Parameters can include both certificate graphs. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {P : X × U → Prop} {f g u : X → U}

theorem exists_mem (t : Term Γ f) (p : Def V (up Γ id) P) :
    Def V Γ (fun x => ∃ y, Mem V y (f x) ∧ P (x,y)) := by
  classical
  by_cases n : Nonempty U
  · exact p.exIn t (fun _ _ => ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩)
      (Classical.choice n)
  exact (Def.eq t t).congr fun x => (n ⟨f x⟩).elim

theorem forall_mem (t : Term Γ f) (p : Def V (up Γ id) P) :
    Def V Γ (fun x => ∀ y, Mem V y (f x) → P (x,y)) :=
  (exists_mem t p.neg).neg.congr fun _ => by simp

theorem pair (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    Def V Γ (fun x => Graph.Pair V (f x) (g x) (u x)) := by
  refine ⟨Val.Bounded.ordered 8 9 10,Val.Bounded.ordered_small (.inr (by decide)),
    fun i => if i = 8 then f else if i = 9 then g else u,?_,fun x => ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  simp [EdgeCode.Sat,Val.Bounded.ordered_real (by unfold Delta.Clean; omega : Delta.Clean 8)
    (by unfold Delta.Clean; omega : Delta.Clean 9)
    (by unfold Delta.Clean; omega : Delta.Clean 10)]

theorem trans_set (t : Term Γ f) : Def V Γ (fun x => Head.Trans V (f x)) :=
  forall_mem t (forall_mem (Term.snd _ _) (Def.mem (Term.snd _ _) ((t.fst id).fst id)))

theorem unionSet (H : HeadData V) (x : U) :
    ∃ y, ∀ z, Mem V z y ↔ ∃ w, Mem V w x ∧ Mem V z w := by
  have q := H.base _ .union (fun _ => x) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,Mem,
    update_self,update_of_ne] using q

theorem parts (H : HeadData V) (a : U) :
    ∃ b, ∀ p, Mem V p a → ∀ i j, Graph.Pair V p i j → Mem V i b ∧ Mem V j b := by
  obtain ⟨s,hs⟩ := unionSet H a
  obtain ⟨b,hb⟩ := unionSet H s
  refine ⟨b,?_⟩
  rintro p m i j ⟨_,d,_,q,r⟩
  have hd := (hs d).mpr ⟨p,m,(r d).mpr (.inr rfl)⟩
  exact ⟨(hb i).mpr ⟨d,hd,(q _).mpr (.inl rfl)⟩,
    (hb j).mpr ⟨d,hd,(q _).mpr (.inr rfl)⟩⟩

theorem minimal (H : HeadData V) {P : U → Prop} {a : U} (o : Head.Ord V a)
    (d : Def V {id} P) (h : ∃ i, Mem V i a ∧ P i) :
    ∃ i, Mem V i a ∧ P i ∧ ∀ j, Mem V j i → ¬ P j := by
  obtain ⟨p,m,e,t,r⟩ := d
  obtain ⟨q,s,f,σ,b,w⟩ := BoundedDef.Def.unary (V:=V) m e t a
  obtain ⟨i,l,u,y⟩ := Canonical.minimum H q s f σ P
    (fun x => (w x).trans (r x)) (b.symm ▸ h)
  rw [b] at l y
  exact ⟨i,l,u,fun j x => y j x (o.1 _ l _ x)⟩

theorem induction (H : HeadData V) {P : U → Prop} {a : U} (o : Head.Ord V a)
    (d : Def V {id} P) (step : ∀ i, Levels.Through V a i → (∀ j, Mem V j i → P j) → P i) :
    ∀ i, Levels.Through V a i → P i := by
  have before (i : U) (m : Mem V i a) : P i := by
    by_contra no
    obtain ⟨j,m,e,l⟩ := minimal H o d.neg ⟨_,m,no⟩
    exact e (step j (.inl m) fun x h => not_not.mp (l x h))
  rintro i (m|rfl)
  · exact before i m
  · exact step _ (.inr rfl) before

theorem ident : Term ({id} : Set (U → U)) id := .inl rfl
#print axioms induction
end OmegaY.PTO.Gap.Thin.PacketTower
