import OneYTruth.Gap.SetTreePassage

/-!
# Absolute histories in fragments closed under finite operations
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

variable {x y r n : Obj A} {M : Obj A → Prop}

/-- A transitive background fragment with elementary finite operations. -/
structure Core (M : Obj A → Prop) : Prop extends Stamp M where
  down : Down M
  omega : M (SetTree.omega A)
  join : ∀ {x y}, M x → M y → ∃ z, M z ∧ Union (V A) x y z

theorem core_L (A : Arithmetic W D) : Core (@L _ W D A) := by
  refine ⟨stamp_L A,fun {_ _} h m => h.down m,omega_L _,?_⟩
  intro x y h k
  obtain ⟨_,_,_,_,s,m,n⟩ := h.common k
  obtain ⟨_,_,_,_,l,_,u⟩ := s.next
  obtain ⟨g,w,e⟩ := (s.step u).join m n
  exact ⟨g,l.member w,e⟩

theorem tree_def (d : Expr Γ p) : Def A Γ (fun x => Tree (V A) (p x)) := by
  refine allObj ?_
  intro Y Δ π m f h
  refine (h.expr.mem (d.comp m)).imp ?_
  let σ (y : Y) (j : ℕ) := if j = 0 then p (π y) else elem (f y)
  have k (j) : Expr Δ (fun y => σ y j) := by
    unfold σ
    split_ifs
    · exact d.comp m
    exact h.expr
  exact (matrix (valid_matrix 0 1) (fun _ _ => False) k).congr fun _ => valid_real _ _

namespace Core
variable (C : Core M)

theorem empty (C : Core M) : M (tag₀ A) := C.num' _

theorem tree (C : Core M) (u : Well (V A) f n) : ∃ b, M b ∧ Tree (V A) b ∧ mem f b := by
  obtain ⟨_,g,k,t⟩ := u
  let P (x : Obj A) := mem x g → ∃ b, M b ∧ Tree (V A) b ∧ mem x b
  have d : Property P := by
    intro X Γ x h
    refine (h.mem (Expr.const _ _)).imp (exObj ?_)
    intro Y Δ π m b a
    exact (C.test a.expr).and ((tree_def a.expr).and ((h.comp m).mem a.expr))
  refine Property.strong (P := P) d ?_ f k
  intro x prev h
  obtain ⟨n,p,l,q⟩ := t _ h
  have mx := C.formula (show Well (V A) x n from ⟨q.arity,g,h,t⟩)
  have insert {b} (m : M b) (a : Tree (V A) b) (e : Shape (V A) b x n p) :
      ∃ b, M b ∧ Tree (V A) b ∧ mem x b := by
    obtain ⟨z,r⟩ := adjoin b x
    have s (u) (v : mem u b) := (r _).mpr (.inl v)
    refine ⟨z,C.add m mx r,?_,(r _).mpr (.inr rfl)⟩
    intro u v
    rcases (r _).mp v with v|rfl
    · exact (a _ v).mono s
    exact ⟨_,_,l,e.mono s⟩
  rcases q with ⟨q,r⟩|⟨q,m,a⟩|⟨q,i,j,r,⟨mi,ai⟩,mj,aj⟩|⟨q,v,s,m,a⟩
  · exact insert C.empty (fun _ m => (zero A _ m).elim) (.inl ⟨q,r⟩)
  · obtain ⟨_,mb,b,u⟩ := prev _ (payload q) m
    exact insert mb b (.inr (.inl ⟨q,u,a⟩))
  · obtain ⟨_,mb,b,u⟩ := prev _ ((pair_down r).1.trans (payload q)) mi
    obtain ⟨_,mc,c,v⟩ := prev _ ((pair_down r).2.trans (payload q)) mj
    obtain ⟨z,mz,w⟩ := C.join mb mc
    have a : Tree (V A) z := by
      intro y t
      rcases (w _).mp t with t|t
      · exact (b _ t).mono (fun _ e => (w _).mpr (.inl e))
      exact (c _ t).mono (fun _ e => (w _).mpr (.inr e))
    exact insert mz a (.inr (.inr (.inl ⟨q,_,_,r,⟨(w _).mpr (.inl u),ai⟩,
      (w _).mpr (.inr v),aj⟩)))
  obtain ⟨_,mb,b,u⟩ := prev _ (payload q) m
  exact insert mb b (.inr (.inr (.inr ⟨q,v,s,u,a⟩)))

def window (C : Core M) : Window (Restrict M) (V A) where
  toPassage := passage C.down C.omega
  nums := fun h => ⟨⟨_,C.numerals _ (h _ (least A).1)⟩,rfl⟩
  read := by
    intro f n h
    let B := passage C.down C.omega
    obtain ⟨b,m,t,u⟩ := C.tree h
    let x : Subtype M := ⟨f,C.formula h⟩
    let d : Subtype M := ⟨b,m⟩
    obtain ⟨y,e⟩ := B.arity_preimage (f := x) h.1
    exact ⟨x,y,rfl,e,(B.arity x y).mpr (e.symm ▸ h.1),d,u,(B.tree _).mpr t⟩

theorem domain (C : Core M) (a d : Subtype M) :
    Val.Domain (Restrict M) a d ↔ Val.Domain (V A) a.val d.val := by
  let B := C.window
  have empty := B.exists_mem (P := Val.Empty (Restrict M)) (Q := Val.Empty (V A)) d B.vacant
  have add := B.forall_mem (P := fun f => ∀ x, Mem (Restrict M) x a →
      ∃ w, Mem (Restrict M) w d ∧ Val.Append (Restrict M) f x w)
    (Q := fun f => ∀ x, Mem (V A) x (B.e a) → ∃ w, Mem (V A) w (B.e d) ∧ Val.Append (V A) f x w) d
    (fun f => B.forall_mem _ (fun x => B.exists_mem _ (fun w => Pass.append B.toPassage w f x)))
  constructor
  · rintro ⟨c,e,r⟩
    refine ⟨?_,empty.mp e,add.mp r⟩
    intro f
    constructor
    · intro m
      let g : Subtype M := ⟨_,C.down d.property m⟩
      exact (B.functionTo a g).mp ((c g).mp m)
    intro h
    let g : Subtype M := ⟨_,C.tuple h (fun _ t => C.down a.property t)⟩
    exact (c g).mpr ((B.functionTo a g).mpr h)
  rintro ⟨c,e,r⟩
  exact ⟨fun f => (B.mem _ _).trans ((c _).trans (B.functionTo a f).symm),
    empty.mpr e,add.mpr r⟩

open Levels
theorem row_absolute (C : Core M) (a d t : Subtype M) :
    RowTest (Restrict M) a d t ↔ RowTest (V A) (a.val) (d.val) (t.val) := by
  let B := C.window
  have adm := B.admissible
  have pre := @Window.admissible_preimage _ _ _ _ B
  have dom := C.domain a d
  constructor
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mp l,?_,?_⟩
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(adm _ _ _ _).mp b⟩
    intro f v n h
    obtain ⟨f,v,n,rfl,rfl,rfl,b⟩ := pre h
    exact (B.entry _ _ _).symm.trans ((r _ _ _ b).trans (Pass.eval B.toPassage _ _ _ _ _ _))
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mpr l,?_,?_⟩
    · intro z m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mp m)
      obtain ⟨f,v,n,rfl,rfl,rfl,h⟩ := pre b
      exact ⟨_,_,_,(B.pair _ _ _).mpr p,h⟩
    intro f v n h
    exact (B.entry _ _ _).trans ((r _ _ _ ((adm _ _ _ _).mp h)).trans
      (Pass.eval B.toPassage _ _ _ _ _ _).symm)

theorem def_absolute (C : Core M) (a b d t : Subtype M) :
    Levels.Def (Restrict M) (tests (Restrict M)) a b d t ↔ Levels.Def (V A) (tests (V A)) (a.val) (b.val) (d.val) (t.val) := by
  let B := C.window
  have legal := B.legal_absolute b d
  have decode := @Window.legal_preimage _ _ _ _ B b d
  have defines := Pass.defines B.toPassage b d t
  constructor
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨x,rfl⟩ := B.down _ _ m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mpr m)
      exact ⟨_,_,(legal _ _).mp l,(defines _ _ _).mp q⟩
    intro f p l
    obtain ⟨f,p,rfl,rfl,h⟩ := decode l
    obtain ⟨x,r,q⟩ := z f p h
    exact ⟨_,(B.mem _ _).mp r,(defines _ _ _).mp q⟩
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mp m)
      obtain ⟨f,p,rfl,rfl,h⟩ := decode l
      exact ⟨_,_,h,(defines _ _ _).mpr q⟩
    intro f p l
    obtain ⟨x,r,q⟩ := z _ _ ((legal _ _).mp l)
    obtain ⟨x,rfl⟩ := B.down _ _ r
    exact ⟨_,(B.mem _ _).mpr r,(defines _ _ _).mpr q⟩

theorem successor_absolute (C : Core M) (g i a : Subtype M) :
    Successor (Restrict M) (tests (Restrict M)) g i a ↔ Successor (V A) (tests (V A)) (g.val) (i.val) (a.val) := by
  let B := C.window
  have r (j : Subtype M) := B.forall_row (P := Levels.Def (Restrict M) (tests (Restrict M)) a)
    (Q := Levels.Def (V A) (tests (V A)) (a.val)) g j (def_absolute C a)
  constructor
  · intro s j l
    obtain ⟨j,rfl⟩ := B.down _ _ l.1
    exact (r j).mp (s _ ((B.before _ _).mpr l))
  intro s j l
  exact (r j).mpr (s _ ((B.before _ _).mp l))

theorem check_absolute (C : Core M) (η g i a v t : Subtype M) :
    CheckRow (Restrict M) (tests (Restrict M)) η g i a v t ↔ CheckRow (V A) (tests (V A)) (η.val) (g.val) (i.val) (a.val) (v.val) (t.val) := by
  let B := C.window
  exact and_congr (B.through _ _) (and_congr (B.single _ _ _ _ _)
    (and_congr (row_absolute C _ _ _)
      (and_congr (imp_congr (B.vacant _) (B.vacant _))
        (and_congr (B.limit _ _ _) (successor_absolute C _ _ _)))))

theorem rows_absolute (C : Core M) (η g : Subtype M) :
    Levels.Rows (Restrict M) (tests (Restrict M)) η g ↔ Levels.Rows (V A) (tests (V A)) (η.val) (g.val) := by
  let B := C.window
  have test := check_absolute C η g
  constructor
  · intro s i a v t h
    obtain ⟨⟨i,rfl⟩,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage h
    exact (test _ _ _ _).mp (s _ _ _ _ ((B.record _ _ _ _ _).mpr h))
  intro s i a v t h
  exact (test _ _ _ _).mpr (s _ _ _ _ ((B.record _ _ _ _ _).mp h))

theorem history_absolute (C : Core M) (η g a : Subtype M) :
    Levels.History (Restrict M) (tests (Restrict M)) η g a ↔ Levels.History (V A) (tests (V A)) (η.val) (g.val) (a.val) := by
  let B := C.window
  refine and_congr (B.ordinal _) (and_congr (B.clean _ _) (and_congr (B.total _ _)
    (and_congr (rows_absolute C _ _) ?_)))
  constructor
  · rintro ⟨v,t,m⟩
    exact ⟨_,_,(B.record _ _ _ _ _).mp m⟩
  rintro ⟨v,t,m⟩
  obtain ⟨_,_,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
  exact ⟨v,t,(B.record _ _ _ _ _).mpr m⟩



#print axioms history_absolute
end Core

end Build

end OmegaY.PTO.Gap.SetTree
