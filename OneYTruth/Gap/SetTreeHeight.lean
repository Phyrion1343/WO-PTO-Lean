import OneYTruth.Gap.SetTreePlace

/-!
# Space between constructible stages

Three nested triangular collapses yield a definable family of limit
ordinals. All places in a row precede every place in any later row.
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
variable {x y r s n h : Obj A}

def Limit (i : Obj A) := ¬∃ j, Levels.Before (V A) j i

theorem limit_step (p : Ord i) (l : Limit i)
    (m : mem j i) (o : Ord k) (v : Levels.Before (V A) j k) : mem k i := by
  rcases compare k i o p with r|rfl|n
  · exact r
  · exact (l ⟨_,v⟩).elim
  rcases v.2 _ n with r|rfl
  · exact (irrefl _ (p.1 _ m _ r)).elim
  exact (irrefl _ m).elim

theorem Stage.room (s : Stage i a d t) (l : Limit i) :
    Shelter (fun x => mem x a) := by
  intro x y m n
  obtain ⟨_,r,_,_,_,h,p⟩ := (s.limit l _).mp m
  obtain ⟨_,v,_,_,_,f,q⟩ := (s.limit l _).mp n
  obtain ⟨k,b,_,_,w,c,e,t⟩ := h.common f p q
  have k₀ : mem k i := t.elim (fun eq => eq.symm ▸ r) (fun eq => eq.symm ▸ v)
  obtain ⟨_,_,_,_,s₁,m₁,h₁⟩ := w.next
  obtain ⟨_,_,_,_,s₂,m₂,h₂⟩ := s₁.next
  obtain ⟨_,_,_,_,s₃,m₃,h₃⟩ := s₂.next
  have k₁ := limit_step s.ord l k₀ s₁.ord m₁
  have k₂ := limit_step s.ord l k₁ s₂.ord m₂
  have k₃ := limit_step s.ord l k₂ s₃.ord m₃
  exact ⟨_,_,_,_,c,e,w.step h₁,s₁.step h₂,s₂.step h₃,(s.nested s₃ k₃).2⟩

theorem Stage.core (s : Stage i a d t) (l : Limit i) (w : mem (omega A) i) :
    Core (fun x => mem x a) := by
  have ωa := ((s.trace _).mp w).1
  let c := s.closed l (s.trans _ ωa _ ((numbers _ _).mpr ⟨_,rfl⟩))
  refine ⟨⟨fun h => h.mem (Expr.const _ _),fun _ m => s.trans _ ωa _ m,
    fun m n => c.pair m n,?_⟩,fun {_ _} m n => s.trans _ m _ n,ωa,?_⟩
  · intro x y z m n u
    obtain ⟨z',h,e⟩ := c.add _ _ m n
    have q : z' = z := ext fun t => (e _).trans (u _).symm
    exact q ▸ h
  intro x y m n
  obtain ⟨_,_,_,_,r,u,e,f,g,k⟩ := s.room l _ _ m n
  obtain ⟨z,l,v⟩ := e.join r u
  exact ⟨z,k _ (old g (old f l)),v⟩

namespace Triangle

theorem rank_bound : ∀ x : Obj A, ∀ y r, Rank x y r → mem x r ∨ x = r := by
  let P (x : Obj A) := ∀ y r, Rank x y r → mem x r ∨ x = r
  have d : Property P := by
    intro X Γ x h
    refine allObj ?_
    intro Y Δ π m y u
    refine allObj ?_
    intro Z Θ ρ n r l
    let α := h.comp (m.trans n)
    exact (rank_def α (u.expr.comp n) l.expr).imp ((α.mem l.expr).or (α.eq l.expr))
  refine Property.induct (P := P) d ?_
  intro x prev y r k
  by_cases m : mem x r
  · exact .inl m
  refine .inr (ordinal_mem k.1.1 k.ord ?_ m)
  intro z l
  obtain ⟨s,e⟩ := rank (show Cell z z from ⟨member_ord k.1.1 l,.inr rfl⟩)
  have p := e.strict k (.inl l)
  rcases prev _ l _ _ e with u|rfl
  · exact k.trans _ p _ u
  exact p

theorem Rank.above (p : Rank x y r) (q : mem i x) : mem i r := by
  rcases rank_bound _ _ _ p with m|rfl
  · exact p.trans _ m _ q
  exact q

theorem Rank.limit (p : Rank x (omega A) r) : Limit r := by
  rintro ⟨y,m,l⟩
  obtain ⟨i,j,q,k⟩ := p.down m
  have step {v} (v₀ : mem v (omega A)) (f : Lt i j x v) : False := by
    have cell : Cell x v := ⟨p.1.1,.inl (p.1.2.elim (fun m => p.1.1.1 _ m _ v₀)
      (fun e => e ▸ v₀))⟩
    obtain ⟨z,u⟩ := rank cell
    have a := q.strict u f
    rcases l _ (u.strict p (.inr ⟨rfl,v₀⟩)) with b|e
    · exact irrefl _ (q.trans _ b _ a)
    exact irrefl _ (e ▸ a)
  rcases k with h|⟨rfl,h⟩
  · exact step ((numbers _ _).mpr ⟨A.raw.zero,rfl⟩) (.inl h)
  obtain ⟨v,rfl⟩ := (numbers _ _).mp h
  exact step ((numbers _ _).mpr ⟨A.raw.S v,rfl⟩)
    (.inr ⟨rfl,(successor _ _ _).mpr (.inr rfl)⟩)

end Triangle

open Triangle

def Pad (h i n z : Obj A) := ∃ r s, Rank h i r ∧ Rank r n s ∧ Rank s (omega A) z

theorem pad_def (h : Obj A) (i : Expr Γ p) (n : Obj A) (z : Expr Γ q) :
    Def A Γ (fun x => Pad h (p x) n (q x)) := by
  refine exObj ?_
  intro Y Δ π m r l
  refine exObj ?_
  intro Z Θ ρ k s t
  let β := l.expr.comp k
  let α := m.trans k
  exact (rank_def (Expr.const _ h) (i.comp α) β).and
    ((rank_def β (Expr.const _ n) t.expr).and
      (rank_def t.expr (Expr.const _ _) (z.comp α)))

theorem pad (p : Ord h) (w : mem (omega A) h) (m : mem i h) (n : N) :
    ∃ z, Pad h i (num A n) z := by
  obtain ⟨r,u⟩ := rank ⟨p,.inl m⟩
  have v := u.above w
  obtain ⟨s,l⟩ := rank ⟨u.ord,.inl (u.trans _ v _ ((numbers _ _).mpr ⟨n,rfl⟩))⟩
  obtain ⟨z,t⟩ := rank ⟨l.ord,.inl (l.above v)⟩
  exact ⟨z,r,s,u,l,t⟩

theorem Pad.limit (p : Pad h i n z) : Limit z := by
  obtain ⟨_,_,_,_,k⟩ := p
  exact k.limit

theorem Pad.ord (p : Pad h i n z) : Ord z := by
  obtain ⟨_,_,_,_,k⟩ := p
  exact k.ord

theorem Pad.above (p : Pad h i n z) (u : mem x h) : mem x z := by
  obtain ⟨_,_,q,r,k⟩ := p
  exact k.above (r.above (q.above u))

theorem Pad.lt (p : Pad h i n x) (q : Pad h j b y) (m : Lt i n j b) : mem x y := by
  obtain ⟨r,s,u,v,k⟩ := p
  obtain ⟨r',s',u',v',k'⟩ := q
  apply k.strict k'
  apply Or.inl
  apply v.strict v'
  rcases m with m|⟨rfl,m⟩
  · exact .inl (u.strict u' (.inr ⟨rfl,m⟩))
  exact .inr ⟨Triangle.unique u u',m⟩

#print axioms pad
#print axioms Stage.core

end Build

end OmegaY.PTO.Gap.SetTree
