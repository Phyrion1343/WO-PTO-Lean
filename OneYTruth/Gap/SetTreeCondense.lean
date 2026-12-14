import OneYTruth.Gap.SetTreeTransfer

/-!
# Internal characterization of the levels and condensation

Closure under finite operations, existence of complete histories at
all indexed ordinals, and coverage by the last levels of histories
suffice to identify a transitive set as a constructible level.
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

variable {M : Obj A → Prop} {x y r : Obj A}

def Cert (M : Obj A → Prop) :=
  ∀ i, M i → Ord i → ∃ g a, M g ∧ M a ∧ Runs (V A) i g a

def Complete (M : Obj A → Prop) :=
  ∀ x, M x → ∃ i g a, M i ∧ M g ∧ M a ∧ Runs (V A) i g a ∧ mem x a

theorem cert_L (A : Arithmetic W D) : Cert (@L _ W D A) := fun _ _ p => placed p

theorem complete_L (A : Arithmetic W D) : Complete (@L _ W D A) := by
  rintro x ⟨i,a,d,t,s,m⟩
  obtain ⟨g,b,u,v,k⟩ := placed s.ord
  obtain ⟨_,_,q⟩ := k.2.2.2.2
  obtain ⟨rfl,_,_⟩ := s.unique ⟨_,_,_,k,q⟩
  exact ⟨i,g,a,ord_L s.ord,u,v,k,m⟩

theorem ords (z : Obj A) (t : Trans z) :
    ∃ j, Ord j ∧ ∀ x, mem x j ↔ mem x z ∧ Ord x := by
  have p : Property (@Ord _ W D A) := fun x => x.ordinal
  obtain ⟨j,k⟩ := p.separate z
  refine ⟨_,⟨?_,fun x m => ((k _).mp m).2.1⟩,k⟩
  intro x m y n
  obtain ⟨l,v⟩ := (k _).mp m
  exact (k _).mpr ⟨t _ l _ n, member_ord v n⟩

theorem condense (c : Core (fun x => mem x b))
    (h : Cert (fun x => mem x b)) (e : Complete (fun x => mem x b)) :
    ∃ i v w, Stage i b v w := by
  obtain ⟨i,p,q⟩ := ords b (fun _ l _ m => c.down l m)
  have l : Limit i := by
    rintro ⟨j,n,t⟩
    obtain ⟨m,o⟩ := (q _).mp n
    have u := c.add m m (before_mem ⟨n,t⟩ p)
    exact irrefl _ ((q _).mpr ⟨u,p⟩)
  obtain ⟨a,d,t,k⟩ := stage p
  have u : a = b := by
    apply ext
    intro z
    rw [k.limit l]
    constructor
    · rintro ⟨j,m,x,y,w,q',n⟩
      obtain ⟨u,v⟩ := (q _).mp m
      obtain ⟨g,r,_,b',l⟩ := h j u v
      obtain ⟨_,_,s⟩ := l.2.2.2.2
      obtain ⟨rfl,_,_⟩ := q'.unique ⟨_,_,_,l,s⟩
      exact c.down b' n
    intro m
    obtain ⟨j,g,x,u,_,_,l,n⟩ := e _ m
    obtain ⟨_,_,w⟩ := l.2.2.2.2
    exact ⟨_,(q _).mpr ⟨u,l.1⟩,_,_,_,⟨_,_,_,l,w⟩,n⟩
  exact ⟨_,_,_,u ▸ k⟩

namespace Skolem
def certAx : Formula :=
  .all 0 (.imp (ordSet 0) (.ex 1 (.ex 2 (Levels.history checks))))

def completeAx : Formula :=
  .all 3 (.ex 0 (.ex 1 (.ex 2 (.and (Levels.history checks) (bel 3 2)))))

theorem cert_matrix : Matrix false certAx :=
  Val.all_matrix _ (Val.imp_matrix FormulaOrdinal
    (Val.ex_matrix _ (Val.ex_matrix _ (Levels.Syntax.history_matrix _))))

theorem complete_matrix : Matrix false completeAx :=
  Val.all_matrix _ (Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _
    (.both (Levels.Syntax.history_matrix _) (.mem _ _)))))

theorem cert_real (c : Core M) (σ : ℕ → Subtype M) :
    On M (Subtype.val ∘ σ) certAx ↔ Cert M := by
  rw [on_real cert_matrix σ (fun _ _ => False)]
  simp (disch := decide) only [certAx,real_all,real_imp,Head.ord_real,
    c.window.ordinal,Real,Levels.history_real (checked _),c.history_absolute,update_self,update_of_ne]
  constructor
  · intro h i m u
    obtain ⟨g,a,k⟩ := h ⟨i,m⟩ u
    exact ⟨_,_,g.property,a.property,k⟩
  intro h i u
  obtain ⟨g,a,m,n,k⟩ := h _ i.property u
  exact ⟨⟨g,m⟩,⟨a,n⟩,k⟩

theorem complete_real (c : Core M) (σ : ℕ → Subtype M) :
    On M (Subtype.val ∘ σ) completeAx ↔ Complete M := by
  rw [on_real complete_matrix σ (fun _ _ => False)]
  simp (disch := decide) only [completeAx,real_all,Real,bel,Levels.history_real (checked _),
    c.history_absolute,update_self,update_of_ne]
  constructor
  · intro h x u
    obtain ⟨i,g,a,k,m⟩ := h ⟨x,u⟩
    exact ⟨_,_,_,i.property,g.property,a.property,k,m⟩
  intro h x
  obtain ⟨i,g,a,u,v,w,k,m⟩ := h _ x.property
  exact ⟨⟨i,u⟩,⟨g,v⟩,⟨a,w⟩,k,m⟩

namespace Collapse
variable (C : Collapse M b)

theorem preserves_add (p : C.map x y) (q : C.map i j)
    (h : Adjoin x i a) (v : C.map a z) : Adjoin y j z := by
  intro u
  rw [C.step v,C.step p]
  constructor
  · rintro ⟨w,m,l⟩
    rcases (h _).mp m with m|rfl
    · exact .inl ⟨w,m,l⟩
    exact .inr (C.unique l q)
  rintro (⟨w,m,l⟩|rfl)
  · exact ⟨_,(h _).mpr (.inl m),l⟩
  exact ⟨_,(h _).mpr (.inr rfl),q⟩

theorem preserves_union (p : C.map x y) (q : C.map i j)
    (h : Union (V A) x i a) (v : C.map a z) : Union (V A) y j z := by
  intro u
  change mem u z ↔ mem u y ∨ mem u j
  rw [C.step v,C.step p,C.step q]
  constructor
  · rintro ⟨w,m,l⟩
    rcases (h _).mp m with m|m
    · exact .inl ⟨w,m,l⟩
    exact .inr ⟨w,m,l⟩
  rintro (⟨_,m,l⟩|⟨_,m,l⟩)
  · exact ⟨_,(h _).mpr (.inl m),l⟩
  exact ⟨_,(h _).mpr (.inr m),l⟩

theorem core (t : Saturated M) (w : C.map (omega A) (omega A)) : Core (fun x => mem x b) := by
  have add (x y) (p : mem x b) (q : mem y b) : ∃ z, mem z b ∧ Adjoin x y z := by
    obtain ⟨_,a⟩ := (C.range _).mp p
    obtain ⟨_,d⟩ := (C.range _).mp q
    obtain ⟨_,m,e⟩ := t.1 _ _ (C.left a) (C.left d)
    obtain ⟨_,l⟩ := (C.domain _).mp m
    exact ⟨_,C.right l,C.preserves_add a d e l⟩
  have c : Closed b := ⟨C.trans,C.trans _ (C.right w) _ ((numbers _ _).mpr ⟨_,rfl⟩),add⟩
  refine ⟨⟨fun h => h.mem (Expr.const _ _),fun _ m => C.trans _ (C.right w) _ m,
    fun m n => c.pair m n,?_⟩,fun {_ _} m n => C.trans _ m _ n,C.right w,?_⟩
  · intro x y z m n u
    obtain ⟨z',h,e⟩ := add _ _ m n
    have q : z' = z := ext fun t => (e _).trans (u _).symm
    exact q ▸ h
  intro x y p q
  obtain ⟨_,a⟩ := (C.range _).mp p
  obtain ⟨_,d⟩ := (C.range _).mp q
  obtain ⟨_,m,e⟩ := t.2 _ _ (C.left a) (C.left d)
  obtain ⟨_,l⟩ := (C.domain _).mp m
  exact ⟨_,C.right l,C.preserves_union a d e l⟩

end Collapse

theorem reflection {φ : Formula} (m : Matrix false φ)
    (h : Trans a) (l : ∀ x, mem x a → L x) (w : mem (omega A) a) :
    ∃ i b d t, Stage i b d t ∧ (∀ x, mem x a → mem x b) ∧
      ∀ σ, (∀ j, mem (σ j) a) → (On L σ φ ↔ On (fun x => mem x b) σ φ) := by
  have p := ((stable_extensional A).and (stable_saturated A)).and
    (((stable_reflect A cert_matrix).and (stable_reflect A complete_matrix)).and (stable_reflect A m))
  obtain ⟨M,b,s,⟨⟨e,u⟩,⟨f,g⟩,r⟩,C,k⟩ := hull p h l w
  have ωb := k _ w
  have c := C.core u ωb
  let σ : ℕ → Subtype (@L _ W D A) := fun _ => ⟨_,omega_L A⟩
  let ρ : ℕ → {x : Obj A // mem x b} := fun _ => ⟨_,C.right ωb⟩
  have cert := (cert_real c ρ).mp ((f b C e _ _ (fun _ => ωb)).mp
    ((cert_real (core_L _) σ).mpr (cert_L _)))
  have complete := (complete_real c ρ).mp ((g b C e _ _ (fun _ => ωb)).mp
    ((complete_real (core_L _) σ).mpr (complete_L _)))
  obtain ⟨i,d,t,z⟩ := condense c cert complete
  exact ⟨_,_,_,_,z,fun _ m => C.right (k _ m),fun σ p => r _ C e σ σ (fun i => k _ (p i))⟩

#print axioms reflection
end Skolem

end Build

end OmegaY.PTO.Gap.SetTree
