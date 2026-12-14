import OneYTruth.Gap.SetTreeHeight

/-!
# Placement of every constructible history in the class it defines

A fixed ordinal bound above the target gives three increasing limit
levels for each preceding index. The first collects all earlier
histories and supplies the valuation set. The second supplies truth,
and the third contains the completed history.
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
variable {x y s r n h : Obj A}

theorem Stage.room_step (p : Stage i a d t) (q : Stage j b v w) (l : Limit j)
    (m : mem i j) : ∃ c, Step (V A) a c ∧ ∀ z, mem z c → mem z b := by
  obtain ⟨_,_,_,_,s,h,u⟩ := p.next
  exact ⟨_,p.step u,(q.nested s (limit_step q.ord l m s.ord h)).2⟩

theorem prior_inside (C : Core (fun x => mem x r))
    (C₀ : Ord i) (h : Step (V A) r s) (mi : mem i r)
    (prev : ∀ j, mem j i → ∃ g a, mem g r ∧ mem a r ∧ Runs (V A) j g a) :
    ∃ g, mem g s ∧ ∀ z, mem z g ↔ Prior i z := by
  let n : Inside (V A) r := ⟨_,mi⟩
  obtain ⟨g,l,p⟩ := h.one n scan_matrix
  refine ⟨g,l,fun z => (p _).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,u⟩
    obtain ⟨j,k,a,m,w,v⟩ := (scan_real _).mp u
    have q := (C.history_absolute j k a).mp v
    obtain ⟨i',b,v,t,o,p⟩ := q.2.1 _ w
    exact ⟨i',b,v,t,o.elim (fun y => C₀.1 _ m _ y) (fun e => e.symm ▸ m),
      ⟨j.val,k.val,a.val,q,⟨x.val,w,p⟩⟩,triple.mp p⟩
  rintro ⟨j,b,v,t,m,k,rfl⟩
  obtain ⟨u,a,e,f,q⟩ := prev _ m
  obtain ⟨d',t',w⟩ := q.2.2.2.2
  obtain ⟨rfl,rfl,rfl⟩ := k.unique ⟨_,_,_,q,w⟩
  let j' : Inside (V A) r := ⟨_,C.down mi m⟩
  let u' : Inside (V A) r := ⟨_,e⟩
  let a' : Inside (V A) r := ⟨_,f⟩
  have o := row.mp w
  exact ⟨⟨_,C.down e o⟩,rfl,(scan_real _).mpr ⟨j',u',a',m,o,(C.history_absolute j' u' a').mpr q⟩⟩

theorem placed_step {j₀ j₁ j₂ a₀ a₁ a₂ d₀ d₁ d₂ t₀ t₁ t₂ : Obj A}
    (p : Stage i a d t)
    (s₀ : Stage j₀ a₀ d₀ t₀) (s₁ : Stage j₁ a₁ d₁ t₁) (s₂ : Stage j₂ a₂ d₂ t₂)
    (l₀ : Limit j₀) (l₁ : Limit j₁) (l₂ : Limit j₂)
    (w : mem (omega A) j₀) (u : mem i j₀) (m : mem j₀ j₁) (n : mem j₁ j₂)
    (prev : ∀ j, mem j i → ∃ g a, mem g a₀ ∧ mem a a₀ ∧ Runs (V A) j g a) :
    ∃ g, mem g a₂ ∧ mem a a₂ ∧ Runs (V A) i g a := by
  have w₁ := s₁.ord.1 _ m _ w
  have w₂ := s₂.ord.1 _ n _ w₁
  have C₀ := s₀.core l₀ w
  have C₁ := s₁.core l₁ w₁
  have C₂ := s₂.core l₂ w₂
  obtain ⟨_,k,r⟩ := s₀.room_step s₁ l₁ m
  obtain ⟨_,b,h⟩ := s₁.room_step s₂ l₂ n
  have up := (s₁.nested s₀ m).2
  have push := (s₂.nested s₁ n).2
  have mi := ((s₀.trace _).mp u).1
  have ma := (s₀.nested p u).1
  have md := r _ (Cuts.place_val C₀ k ma p.truth.1)
  have mt := h _ (Cuts.place C₁ (s₁.room l₁) b (up _ ma) md p.truth)
  obtain ⟨g,mg,v⟩ := prior_inside C₀ p.ord k mi prev
  have mr := C₂.pair (push _ (up _ mi)) (C₂.pair (push _ (up _ ma)) (C₂.pair (push _ md) mt))
  obtain ⟨z,q⟩ := adjoin g (record i a d t)
  have mz := C₂.add (push _ (r _ mg)) mr q
  obtain ⟨u',a',f⟩ := history _ p.ord
  obtain ⟨d',t',l⟩ := f.2.2.2.2
  obtain ⟨rfl,rfl,rfl⟩ := p.unique ⟨_,_,_,f,l⟩
  have eq : u' = z := by
    apply ext
    intro x
    rw [q,v]
    constructor
    · intro w
      obtain ⟨j,y,e,s,m,t⟩ := f.2.1 _ w
      have a : Stage j y e s := ⟨_,_,_,f,⟨x,w,t⟩⟩
      rcases m with m|rfl
      · exact .inl ⟨_,_,_,_,m,a,triple.mp t⟩
      obtain ⟨rfl,rfl,rfl⟩ := p.unique a
      exact .inr (triple.mp t)
    rintro (⟨j,y,e,s,m,a,rfl⟩|rfl)
    · obtain ⟨_,_,_,w⟩ := f.2.2.1 _ (.inl m)
      obtain ⟨rfl,rfl,rfl⟩ := a.unique ⟨_,_,_,f,w⟩
      exact row.mp w
    exact row.mp l
  subst u'
  exact ⟨_,mz,push _ (up _ ma),f⟩

def Stored (h i : Obj A) := mem i h → ∃ j b v w g a, Pad h i (tag₂ A) j ∧
  Stage j b v w ∧ mem g b ∧ mem a b ∧ Runs (V A) i g a

theorem stored_def (h : Obj A) : Property (Stored h) := by
  intro X Γ i a
  refine (a.mem (Expr.const _ _)).imp (exObj ?_)
  intro Y Δ π m j e
  refine exObj ?_
  intro Z Θ ρ n b f
  refine exObj ?_
  intro T Λ τ u v k
  refine exObj ?_
  intro S Ξ σ t w c
  refine exObj ?_
  intro B Φ ψ l g d
  refine exObj ?_
  intro E Ψ ω' x y q
  let r₀ := l.trans x
  let r₁ := t.trans r₀
  let r₂ := u.trans r₁
  let r₃ := n.trans r₂
  let α := a.comp (m.trans r₃)
  let β := e.expr.comp r₃
  let γ := f.expr.comp r₂
  let δ := d.expr.comp x
  exact (pad_def h α _ β).and
    ((stage_def β γ (k.expr.comp r₁) (c.expr.comp r₀)).and
      ((δ.mem γ).and ((q.expr.mem γ).and (run_def α δ q.expr))))

theorem store_all (p : Ord h) (w : mem (omega A) h) : ∀ i, Stored h i := by
  refine Property.induct (P := Stored h) (stored_def h) ?_
  intro i prev m
  obtain ⟨a,d,t,r⟩ := stage (member_ord p m)
  obtain ⟨j₀,u₀⟩ := pad p w m A.raw.zero
  obtain ⟨j₁,u₁⟩ := pad p w m (A.raw.S A.raw.zero)
  obtain ⟨j₂,u₂⟩ := pad p w m (A.raw.S (A.raw.S A.raw.zero))
  obtain ⟨_,_,_,s₀⟩ := stage u₀.ord
  obtain ⟨_,_,_,s₁⟩ := stage u₁.ord
  obtain ⟨_,_,_,s₂⟩ := stage u₂.ord
  have m₀ := u₀.lt u₁ (.inr ⟨rfl,(successor _ _ _).mpr (.inr rfl)⟩)
  have m₁ := u₁.lt u₂ (.inr ⟨rfl,(successor _ _ _).mpr (.inr rfl)⟩)
  have l := placed_step r s₀ s₁ s₂ u₀.limit u₁.limit u₂.limit (u₀.above w) (u₀.above m) m₀ m₁
  have sup (j) (e : mem j i) := prev j e (p.1 _ m _ e)
  obtain ⟨g,mg,ma,u⟩ := l (by
    intro j e
    obtain ⟨_,_,_,_,_,_,u,s,mg,ma,l⟩ := sup j e
    have k := (s₀.nested s (u.lt u₀ (.inl e))).2
    exact ⟨_,_,k _ mg,k _ ma,l⟩)
  exact ⟨_,_,_,_,_,_,u₂,s₂,mg,ma,u⟩

theorem bound (p : Ord i) : ∃ h, Ord h ∧ mem (omega A) h ∧ mem i h := by
  rcases compare i _ p (omega_ord _) with m|rfl|m
  · obtain ⟨h,o,n⟩ := ordinal_next (omega_ord A)
    exact ⟨_,o,n.1,o.1 _ n.1 _ m⟩
  · obtain ⟨h,o,n⟩ := ordinal_next p
    exact ⟨_,o,n.1,n.1⟩
  obtain ⟨h,o,n⟩ := ordinal_next p
  exact ⟨_,o,o.1 _ n.1 _ m,n.1⟩

theorem placed (p : Ord i) : ∃ g a, L g ∧ L a ∧ Runs (V A) i g a := by
  obtain ⟨h,o,w,m⟩ := bound p
  obtain ⟨_,_,_,_,_,_,_,s,k,l,u⟩ := store_all o w i m
  exact ⟨_,_,s.member k,s.member l,u⟩

#print axioms placed

end Build

end OmegaY.PTO.Gap.SetTree
