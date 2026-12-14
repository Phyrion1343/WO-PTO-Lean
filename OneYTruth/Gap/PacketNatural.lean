import OneYTruth.Gap.PacketExtract

/-! The length used in a cut is still an internal natural, even if the
original index is nonstandard. We bound both coordinates in a hypothetical
initial copy of omega, using bounded separation in the ambient structure. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V} {k : ℕ} {N : Num V}

theorem numeral (H : HeadData V) {n : ℕ} (h : Check.NatAt V n x) :
    Mem V x H.omega := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z,m,e⟩ := zero H
    exact zero_eq H e h ▸ m
  | succ n ih =>
    obtain ⟨z,l,p⟩ := h
    obtain ⟨w,m,s⟩ := H.least.1.2 _ (ih l)
    have e := Canonical.ext H w x fun u => (s u).trans (p u).symm
    exact e ▸ m

theorem greatest (H : HeadData V) (m : Mem V a H.omega)
    {P : U → Prop} (defn : Def V {id} P)
    (ex : ∃ x, Mem V x a ∧ P x) :
    ∃ x, Mem V x a ∧ P x ∧ ∀ y, Mem V y a → P y → ¬Mem V x y := by
  let F := fun z => ∀ y, Mem V y a → P y → Mem V y z
  have pd : Def V (up {id} id) (fun p : U × U => P p.2) :=
    defn.comp Prod.snd (by rintro _ rfl; exact Term.snd _ id)
  have fd : Def V {id} F :=
    forall_mem (Term.const a) (pd.imp (Def.mem (Term.snd _ id) (ident.fst id)))
  have oa := PairLex.member_ord (omega_ord H) m
  have h : ∃ z, Mem V z H.omega ∧ F z ∧ ∀ x, Mem V x z → ¬ F x := by
    by_cases t : ∃ z, Mem V z a ∧ F z
    · obtain ⟨z,r,p,q⟩ := minimal H oa fd t
      exact ⟨z,(omega_ord H).1 _ m _ r,p,q⟩
    exact ⟨a,m,fun _ u _ => u,fun x u v => t ⟨x,u,v⟩⟩
  obtain ⟨z,u,p,q⟩ := h
  rcases Val.Bounded.decompose H u with e|⟨x,hx,s⟩
  · obtain ⟨v,m,w⟩ := ex
    exact (e v (p v m w)).elim
  have bad := q _ hx
  unfold F at bad
  push Not at bad
  obtain ⟨y,b,c,d⟩ := bad
  obtain rfl := ((s _).mp (p y b c)).resolve_left d
  refine ⟨y,b,c,fun t r h l => ?_⟩
  rcases (s _).mp (p t r h) with n|rfl
  · exact irreflexive H _ (oa.2 _ b _ n _ l)
  · exact irreflexive H _ l

theorem finite_box (H : HeadData V) {mul : Bool} (ma : Mem V a H.omega)
    (mb : Mem V b H.omega) :
    ∃ p q, Mem V p H.omega ∧ Mem V q H.omega ∧
      ∀ i j, Index.Point V mul a b i j → Mem V i p ∧ Mem V j q := by
  cases mul
  · obtain ⟨z,m,e⟩ := zero H
    obtain ⟨s,n,w⟩ := H.least.1.2 _ m
    obtain ⟨p,r,t⟩ := H.least.1.2 _ n
    have os : Index.One V s := ⟨z,e,fun u => by
      rw [w]; simp [show ¬ Mem V u z from e u]⟩
    have L : ∃ q, Mem V q H.omega ∧ Below V a q ∧ Below V b q := by
      by_cases h : Mem V a b
      · exact ⟨b,mb,(omega_ord H).2 _ mb _ h,fun _ v => v⟩
      exact ⟨a,ma,fun _ v => v,smaller H (PairLex.member_ord (omega_ord H) ma)
        (PairLex.member_ord (omega_ord H) mb) h⟩
    obtain ⟨q,l,u,v⟩ := L
    refine ⟨p,q,r,l,?_⟩
    rintro i j (⟨g,jm⟩|⟨g,jm⟩)
    · exact ⟨(t _).mpr (.inl (zero_in_one H g os)),u _ jm⟩
    · exact ⟨(t _).mpr (.inr (one_eq H g os)),v _ jm⟩
  · exact ⟨b,a,mb,ma,fun _ _ h => h⟩

theorem finite_op (H : HeadData V) {mul : Bool} (op : Index.Op V mul a b c)
    (ma : Mem V a H.omega) (mb : Mem V b H.omega) : Mem V c H.omega := by
  obtain ⟨A⟩ := chart op
  obtain ⟨p,q,mp,mq,box⟩ := finite_box H (mul:=mul) ma mb
  by_contra h
  have sub := smaller H A.ord (omega_ord H) h
  let P := fun i => ∃ j, Mem V j q ∧ ∃ n, Mem V n H.omega ∧ Index.Row V A.graph i j n
  have df : Def V {id} P :=
    exists_mem (Term.const q) (exists_mem (Term.const H.omega)
      (row H A.graph ((ident.fst id).fst id) ((Term.snd _ id).fst id) (Term.snd _ id)))
  obtain ⟨z,mz,_⟩ := zero H
  obtain ⟨u,v,r⟩ := A.onto _ (sub _ mz)
  obtain ⟨l,w⟩ := box _ _ (A.clean.typed r).1
  obtain ⟨i,_,hi,bi⟩ := greatest H mp df ⟨u,l,v,w,z,mz,r⟩
  let Q := fun j => ∃ n, Mem V n H.omega ∧ Index.Row V A.graph i j n
  have dq : Def V {id} Q := exists_mem (Term.const H.omega)
    (row H A.graph (Term.const i) (ident.fst id) (Term.snd _ id))
  obtain ⟨j,_,⟨n,mn,rr⟩,bj⟩ := greatest H mq dq hi
  obtain ⟨s,t,b⟩ := omega_open H _ mn
  obtain ⟨x,y,k⟩ := A.onto _ (sub _ b)
  obtain ⟨mx,my⟩ := box _ _ (A.clean.typed k).1
  rcases (A.cmp _ _ _ rr _ _ _ k).2.mp t with e|⟨rfl,e⟩
  · exact bi x mx ⟨y,my,s,b,k⟩ e
  · exact bj y my ⟨s,b,k⟩ e

#print axioms finite_op
end OmegaY.PTO.Gap.Thin.PacketTower
