import OneYTruth.Gap.SetTreeLocal

/-!
# Constructing each required partial truth table inside a limit level

The extension from one more node is a definition using an ordered
pair of pairs as parameter. All formulas and all assignments are
internal objects, with no bound on their standard sizes.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

open Parse

def Shelter (M : Obj A → Prop) :=
  ∀ x y, M x → M y → ∃ p q b c, mem x p ∧ mem y p ∧
    Step (V A) p q ∧ Step (V A) q b ∧ Step (V A) b c ∧ ∀ z, mem z c → M z

theorem old {x : Obj A} (s : Step (V A) a b) (h : mem x a) : mem x b := by
  obtain ⟨g,j,e⟩ := s.one ⟨x,h⟩ (.mem 0 8)
  have eq : g = x := ext fun z => (e _).trans
    ⟨fun ⟨_,p,l⟩ => p ▸ l,fun l => ⟨⟨z,s.tr _ h _ l⟩,rfl,l⟩⟩
  exact eq ▸ j

def inside (tr : Trans a) (w : mem (omega A) a) : Passage (inner (V A) a) (V A) :=
  Core.passage (M := fun x => mem x a) (fun {_ _} m n => tr _ m _ n) w

namespace Cuts
open Truth.Partial
variable {s p x y n r : Obj A}

theorem code_down (tr : Head.Trans (V A) p) (w : Mem (V A) (omega A) p)
    {c a d t f : Inside (V A) p} (q : Code (V A) c.val a.val d.val t.val f.val) :
    Code (inner (V A) p) c a d t f := by
  obtain ⟨x,y,e,g,h⟩ := q
  obtain ⟨l,r⟩ := pair_mem tr c.property e
  let B := inside tr w
  exact ⟨⟨x,l⟩,⟨y,r⟩,(B.pair _ _ _).mpr e,(B.pair _ _ _).mpr g,(B.pair _ _ _).mpr h⟩

theorem code_real (tr : Head.Trans (V A) p) (w : Mem (V A) (omega A) p)
    (C : Inside (V A) p) (q : Code (V A) C.val a d t f) (z : Inside (V A) p) :
    EdgeCode.Sat (inner (V A) p) Truth.Partial.grow (singletonEnv z C) ↔ Next (V A) a d t f z.val := by
  obtain ⟨ma,md,mt,mf⟩ := q.mem tr C.property
  let A' : Inside (V A) p := ⟨a,ma⟩
  let D : Inside (V A) p := ⟨d,md⟩
  let T : Inside (V A) p := ⟨t,mt⟩
  let F : Inside (V A) p := ⟨f,mf⟩
  have test := code_down tr w (c := C) (a  := A') (d := D) (t := T) (f := F) q
  exact (grow_real (σ := singletonEnv z C) test).trans
    (Pass.growth (inside tr w) A' D F T z)

theorem grow_table {M : Obj A → Prop} (C₀ : Core M) (h : Shelter M)
    (ma : M a) (md : M d) (mt : M t) (mf : M f) :
    ∃ s, M s ∧ Truth.Grow (V A) a d f t s := by
  let z := pair (pair a d) (pair t f)
  have m : M z := C₀.pair (C₀.pair ma md) (C₀.pair mt mf)
  have c : Code (V A) z a d t f := ⟨_,_,pair_iff.mpr rfl,pair_iff.mpr rfl,pair_iff.mpr rfl⟩
  obtain ⟨p,q,b,u,l,n,e,g,j,k⟩ := h _ _ m C₀.omega
  have step (x) (m : Mem (V A) x p) := old g (old e m)
  have ωb := step _ n
  let C : Inside (V A) b := ⟨z,step _ l⟩
  obtain ⟨s,ms,v⟩ := j.one C grow_matrix
  have member (x) (q : Next (V A) a d t f x) : Mem (V A) x b := by
    obtain ⟨_,md',mt',mf'⟩ := c.mem e.tr l
    rcases q with m'|⟨y,_,q,h,_⟩
    · exact step _ (e.tr _ mt' _ m')
    obtain ⟨u,a',q'⟩ := e.pair g mf' (e.tr _ md' _ h.1)
    exact ((pair_iff.mp q').trans (pair_iff.mp q).symm) ▸ a'
  refine ⟨s,k _ ms,fun x => (v _).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,b'⟩
    exact (code_real j.tr ωb C c x).mp b'
  intro y
  let X : Inside (V A) b := ⟨x,member _ y⟩
  exact ⟨X,rfl,(code_real j.tr ωb C c X).mpr y⟩

theorem joined (h : Step (V A) r s) (w : Mem (V A) (omega A) r)
    (ma : Mem (V A) a r) (md : Mem (V A) d r) :
    ∃ t, Mem (V A) t s ∧ Joined (V A) a d r t := by
  let A' : Inside (V A) r := ⟨a,ma⟩
  let D : Inside (V A) r := ⟨d,md⟩
  let B := inside h.tr w
  obtain ⟨t,l,e⟩ := h.two A' D pair_matrix
  refine ⟨t,l,fun z => (e _).trans ?_⟩
  constructor
  · rintro ⟨z,rfl,q⟩
    obtain ⟨b,u,j,k⟩ := testPair_real.mp q
    exact ⟨_,_,b.property,u.property,j,(Pass.part B A' D b u).mp k⟩
  rintro ⟨b,u,j,k,m,l⟩
  let Z : Inside (V A) r := ⟨z,h.tr _ k _ m⟩
  let X : Inside (V A) r := ⟨b,j⟩
  let Y : Inside (V A) r := ⟨u,k⟩
  exact ⟨Z,rfl,testPair_real.mpr ⟨X,Y,m,(Pass.part B A' D X Y).mpr l⟩⟩


theorem Slice.merge (q : Slice t b s) (l : Slice t c u)
    (e : Union (V A) b c g) (w : Union (V A) s u v) : Slice t g v := by
  intro z
  refine (w _).trans ?_
  change mem z s ∨ mem z u ↔ _
  rw [q,l]
  constructor
  · rintro (⟨m,f,y,k,h⟩|⟨m,f,y,k,h⟩)
    · exact ⟨m,_,_,k,(e _).mpr (.inl h)⟩
    exact ⟨m,_,_,k,(e _).mpr (.inr h)⟩
  rintro ⟨m,f,y,k,h⟩
  rcases (e _).mp h with h|h
  · exact .inl ⟨m,_,_,k,h⟩
  exact .inr ⟨m,_,_,k,h⟩

theorem supply {M : Obj A → Prop} (C : Core M) (S : Shelter M)
    (ma : M a) (md : M d) (q : RowTest (V A) a d t) (u : Well (V A) f n) :
    ∃ b s, M b ∧ M s ∧ Tree (V A) b ∧ mem f b ∧ Slice t b s := by
  obtain ⟨_,g,k,r⟩ := u
  let P (x : Obj A) := mem x g → ∃ b s, M b ∧ M s ∧ Tree (V A) b ∧ mem x b ∧ Slice t b s
  have d : Property P := by
    intro X Γ x h
    refine (h.mem (Expr.const _ _)).imp (exObj ?_)
    intro Y Δ π m b a
    refine exObj ?_
    intro Z Θ ρ n s l
    let β := a.expr.comp n
    exact (C.test β).and ((C.test l.expr).and ((tree_def β).and
      (((h.comp (m.trans n)).mem β).and (slice_def t β l.expr))))
  refine Property.strong (P := P) d ?_ f k
  intro x prev h
  obtain ⟨n,p,l,u⟩ := r _ h
  have mx := C.formula (show Well (V A) x n from ⟨u.arity,g,h,r⟩)
  have insert {b s} (m : M b) (ms : M s) (a : Tree (V A) b) (e : Shape (V A) b x n p)
      (z : Slice t b s) :
      ∃ b s, M b ∧ M s ∧ Tree (V A) b ∧ mem x b ∧ Slice t b s := by
    obtain ⟨v,i⟩ := adjoin b x
    obtain ⟨j,mj,w⟩ := grow_table C S ma md ms mx
    have b₀ (u) (v : mem u b) := (i _).mpr (.inl v)
    refine ⟨v,j,C.add m mx i,mj,?_,(i _).mpr (.inr rfl),z.extend q a ⟨_,_,l,e⟩ i w⟩
    intro u v
    rcases (i _).mp v with v|rfl
    · exact (a _ v).mono b₀
    exact ⟨_,_,l,e.mono b₀⟩
  rcases u with ⟨u,j⟩|⟨u,m,a⟩|⟨u,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨u,v,s,m,a⟩
  · refine insert C.empty C.empty (fun _ m => (zero A _ m).elim) (.inl ⟨u,j⟩) ?_
    exact fun z => iff_of_false (zero A _) (fun ⟨_,_,_,_,l⟩ => zero A _ l)
  · obtain ⟨_,_,mb,ms,b,x,z⟩ := prev _ (payload u) m
    exact insert mb ms b (.inr (.inl ⟨u,x,a⟩)) z
  · obtain ⟨_,_,mb,ms,b,x,l⟩ := prev _ ((pair_down q).1.trans (payload u)) mi
    obtain ⟨_,_,mc,mt,c,y,k⟩ := prev _ ((pair_down q).2.trans (payload u)) mj
    obtain ⟨z,mz,w⟩ := C.join mb mc
    obtain ⟨_,mq,e⟩ := C.join ms mt
    have a : Tree (V A) z := by
      intro y t
      rcases (w _).mp t with t|t
      · exact (b _ t).mono (fun _ e => (w _).mpr (.inl e))
      exact (c _ t).mono (fun _ e => (w _).mpr (.inr e))
    exact insert mz mq a (.inr (.inr (.inl ⟨u,_,_,q,⟨(w _).mpr (.inl x),ai⟩,
      (w _).mpr (.inr y),aj⟩))) (l.merge k w e)
  obtain ⟨_,_,mb,ms,b,x,z⟩ := prev _ (payload u) m
  exact insert mb ms b (.inr (.inr (.inr ⟨u,v,s,x,a⟩))) z

theorem place (C : Core (fun x => mem x r)) (S : Shelter (fun x => mem x r))
    (h : Step (V A) r s) (ma : mem a r) (md : mem d r) (q : RowTest (V A) a d t) :
    mem t s := by
  obtain ⟨y,m,w⟩ := joined h C.omega ma md
  have e : y = t := by
    apply ext
    intro z
    refine (w _).trans ?_
    constructor
    · rintro ⟨b,u,_,_,k,v⟩
      exact ((restrict_part q v z).mp k).1
    intro l
    obtain ⟨f,v,n,p,j⟩ := q.2.1 _ l
    obtain ⟨b,u,mb,mu,v',k,t⟩ := supply C S ma md q j.2.2
    exact ⟨_,_,mb,mu,(t _).mpr ⟨l,_,_,pair_iff.mp p,k⟩,t.part q v'⟩
  exact e ▸ m

theorem place_val (C : Core (fun x => mem x r))
    (h : Step (V A) r s) (ma : mem a r) (q : Val.Domain (V A) a d) :
    mem d s := by
  let a' : Inside (V A) r := ⟨a,ma⟩
  obtain ⟨g,u,p⟩ := h.one a' (Val.functionTo_matrix 8 0)
  have e : g = d := by
    apply ext
    intro z
    refine (p z).trans (Iff.trans ?_ (q.1 z).symm)
    constructor
    · rintro ⟨f,rfl,e⟩
      exact (Core.functionTo C.down C.omega a' f).mp ((Val.functionTo_real _ _).mp e)
    intro k
    let f : Inside (V A) r := ⟨z,C.tuple k (fun _ m => C.down ma m)⟩
    exact ⟨f,rfl,(Val.functionTo_real _ _).mpr ((Core.functionTo C.down C.omega a' f).mpr k)⟩
  exact e ▸ u

#print axioms place
#print axioms place_val
end Cuts

end Build

end OmegaY.PTO.Gap.SetTree
