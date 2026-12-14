import OneYTruth.Gap.PacketNatural

/-! Decode ranks of a^k into lexicographically ordered grid words.
The code relation is bounded definable for each fixed external k. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V} {k : ℕ} {N : Num V}

open GridFormula

structure Decoder (V : ℕ → U → U → Prop) (k : ℕ) (a b : U) where
  read : U → U → Prop
  total : ∀ i, Mem V i b → ∃ w, GridFormula.Word V (List.replicate k a) w ∧ read i w
  mono : ∀ {i j w v}, Mem V i j → Mem V j b → read i w → read j v → GridFormula.Earlier V k w v
  small : ∀ {X : Type} {Γ : Set (X → U)} {f g : X → U}, Term Γ f → Term Γ g →
    Def V Γ (fun x => read (f x) (g x))

theorem decode (H : HeadData V) (p : Index.Power V k a b) :
    Nonempty (Decoder V k a b) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨_,z,e,h⟩ := p
    refine ⟨⟨fun i _ => i = i,fun _ _ => ⟨z,e,rfl⟩,?_,fun l _ => Def.eq l l⟩⟩
    intro i j w v m n _ _
    rcases (h j).mp n with rfl|rfl <;> exact (e _ m).elim
  | succ k ih =>
    obtain ⟨s,p,op⟩ := p
    obtain ⟨D⟩ := ih p
    obtain ⟨A⟩ := chart op
    let R := fun i w => ∃ x, Mem V x a ∧ ∃ j, Mem V j s ∧ ∃ u,
      Index.Row V A.graph x j i ∧ Graph.Pair V w x u ∧ D.read j u
    refine ⟨⟨R,?_,?_,?_⟩⟩
    · intro i m
      obtain ⟨x,j,r⟩ := A.onto _ m
      obtain ⟨u,v⟩ := (A.clean.typed r).1
      obtain ⟨t,h,f⟩ := D.total j v
      obtain ⟨w,l⟩ := Levels.History.pair_exists H x t
      rw [List.replicate_succ]
      exact ⟨w,⟨x,t,l,.inl u,h⟩,x,u,j,v,t,r,l,f⟩
    · rintro i j w v m _ ⟨x,_,l,_,s,r,u,h⟩ ⟨y,_,t,mt,q,p,d,f⟩
      refine ⟨x,s,y,q,u,d,?_⟩
      rcases (A.cmp _ _ _ r _ _ _ p).2.mp m with e|⟨e,b⟩
      · exact .inl e
      exact .inr ⟨e,D.mono b mt h f⟩
    · intro X Γ f g l r
      let I := ((Term.snd Γ (id : U → U)).fst (id : U → U)).fst (id : U → U)
      let J := (Term.snd (up Γ (id : U → U)) (id : U → U)).fst (id : U → U)
      let val := ((l.fst (id : U → U)).fst (id : U → U)).fst (id : U → U)
      let obj := ((r.fst (id : U → U)).fst (id : U → U)).fst (id : U → U)
      have z := exists_mem (Term.const a) (exists_mem (Term.const s)
        (exists_mem (r.fst id |>.fst id) (exists_mem (Term.snd _ id)
          (((row H A.graph I J val).fst id).and
           ((pair (obj.fst id) (I.fst id) (Term.snd _ id)).and
            (D.small (J.fst id) (Term.snd _ id)))))))
      apply z.congr
      intro z
      constructor
      · rintro ⟨x,m,j,n,_,_,u,_,p⟩
        exact ⟨x,m,j,n,u,p⟩
      · rintro ⟨x,m,j,n,u,q,h,e⟩
        obtain ⟨c,d,k,t,v⟩ := h
        exact ⟨x,m,j,n,d,(v _).mpr (.inr rfl),u,(t _).mpr (.inr rfl),q,⟨c,d,k,t,v⟩,e⟩

#print axioms decode
end OmegaY.PTO.Gap.Thin.PacketTower
