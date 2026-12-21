import OneYTruth.WeakTR.PinnedRows

/-! A single reflection handles every charged triple in an internally finite diagram, even when two columns have several connecting rows. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical
structure Many (s : Source.Model true B) (F G C : Obj A → Obj A)
    (u c i D₀ : Obj A) : Prop where
  defn : MapDef G
  high : ∀ x, mem x u → mem D₀ (G x)
  bound : ∀ x, mem x u → mem (G x) (F c)
  fixed : ∀ x, mem x c → G x = F x
  order : ∀ x y, mem x y → mem y u → mem (G x) (G y)
  inner : ∀ j x y, mem j u → mem x y → mem y u →
    (language s A).edge (C (pair j j)) (F x) (F y) →
    (language s A).edge (C (pair j j)) (G x) (G y)
  ends : ∀ j x, mem j u → mem x u → mem (C (pair j j)) i →
    (language s A).edge (C (pair j j)) (F x) (F u) →
    (language s A).edge (C (pair j j)) (G x) (F c)

theorem reflect_many (n : N) (u₀ : u = num A (A.raw.S n))
    (cu : mem c u) (r : Above F u D₀) (v : MapDef C)
    (p : ∀ x, mem (C x) D₀)
    (t : (language s A).edge i (F c) (F u)) :
    ∃ G, Many s F G C u c i D₀ := by
  obtain ⟨H,h,l,f,_,m⟩ := blend s (F:=F) (C:=C) r.defn v u D₀
  let a := A.raw.S (A.raw.S n)
  obtain ⟨d,z,g,e,b⟩ := product s a (F c)
  have dn (x) : mem x (num A a) ↔ Through x u := by rw [u₀]; exact SetTree.successor A _ x
  have ou : IsOrd u := u₀.symm ▸ numeral_ord A _
  have du := (dn u).mpr (.inr rfl)
  have j (x) (k : mem x u) := z.paired.mpr (And.intro du ((dn x).mpr (.inl k)))
  have y₀ : mem (num A n) u := u₀.symm ▸ (SetTree.successor A n _).mpr (.inr rfl)
  have top := r.inc _ _ y₀ (.inr rfl)
  have base := r.high _ (.inl y₀)
  have bound : ∀ x, mem x d → Through (H x) (F (num A n)) := by
    intro x k
    obtain ⟨y,w,b₁,b₂,rfl⟩ := (z _).mp k
    rcases (dn y).mp b₁ with t|rfl
    · rw [m _ _ t]
      exact .inl ((r.toAsc.ordAt (.inl y₀)).1 _ base _ (p _))
    rcases (dn w).mp b₂ with wt|rfl
    · rw [f _ wt]
      have w' : mem w (num A (A.raw.S n)) := u₀ ▸ wt
      exact r.toAsc.mono ((SetTree.successor A n _).mp w') (.inl y₀)
    rw [l]
    exact .inl base
  obtain ⟨H',q⟩ := simultaneous s (F:=H) r.ord top t g b e h bound
  let G x := H' (pair u x)
  have pin (x y) (k : mem x u) (w : Through y u) : H' (pair x y) = C (pair x y) := by
    have k' := z.paired.mpr (And.intro ((dn x).mpr (.inl k)) ((dn y).mpr w))
    have b' : mem (H (pair x y)) (F c) := by
      rw [m _ _ k]
      exact (r.toAsc.ordAt (.inl cu)).1 _ (r.high _ (.inl cu)) _ (p _)
    exact (q.pins _ k' b').trans (m _ _ k)
  refine ⟨G,fun a b => q.available ((Expr.const _ u).pair a) b,?_,
    fun _ k => q.bound _ (j _ k),?_,?_,?_,?_⟩
  · intro x k
    have h₀ := z.paired.mpr (And.intro du du)
    have t₀ : H' (pair u u) = D₀ :=
      (q.pins _ h₀ (by rw [l]; exact r.high _ (.inl cu))).trans l
    rw [← t₀]
    exact q.order _ _ h₀ (j _ k) (by rw [l,f _ k]; exact r.high _ (.inl k))
  · intro x k
    have v₀ : mem x u := ou.1 _ cu _ k
    exact (q.pins _ (j x v₀) (by rw [f _ v₀]; exact r.inc _ _ k (.inl cu))).trans (f x v₀)
  · intro x y k l
    have t₀ : mem x u := ou.1 _ l _ k
    exact q.order _ _ (j _ t₀) (j _ l) (by rw [f _ t₀,f _ l]; exact r.inc _ _ k (.inl l))
  · intro j₀ x y j₁ k l b
    have t₀ : mem x u := ou.1 _ l _ k
    have w := z.paired.mpr (And.intro ((dn j₀).mpr (.inl j₁)) ((dn j₀).mpr (.inl j₁)))
    rw [← pin j₀ j₀ j₁ (.inl j₁)]
    exact q.inner _ _ _ w (j _ t₀) (j _ l) (by rw [m _ _ j₁,f _ t₀,f _ l]; exact b)
  intro j₀ x j₁ k l b
  have w := z.paired.mpr (And.intro ((dn j₀).mpr (.inl j₁)) ((dn j₀).mpr (.inl j₁)))
  rw [← m j₀ j₀ j₁] at l b ⊢
  exact q.ends _ _ w (j _ k) l (by rw [f _ k]; exact b)


theorem Many.joined (k : Many s F G C u c i D₀) (r : Above F u D₀)
    (m : Shift c u v₀ P₀) (o : IsOrd u) :
    Above (stitch u F G P₀) v₀ D₀ := by
  refine ⟨⟨stitch_def s u r.defn k.defn m.graph,by rw [m.endAt]; exact r.ord,?_⟩,?_⟩
  · intro x y xy yv
    unfold stitch
    by_cases l : mem y u
    · have z : mem x u := o.1 _ l _ xy
      rw [if_pos l,if_pos z]
      exact k.order _ _ xy l
    rw [if_neg l]
    have t := m.hi _ l yv
    split
    · next z => exact (r.toAsc.mono (m.lo _ l yv) t).down (r.toAsc.ordAt t) (k.bound _ z)
    next z => exact r.inc _ _ (m.step _ _ z xy yv) t
  intro x t
  unfold stitch
  split
  · next p => exact k.high _ p
  next p => exact r.high _ (m.hi _ p t)

theorem Many.held (k : Many s F G C u c i D₀) (v : mem c u) (o : IsOrd u)
    (t : Retains c u P₀ x y) :
    stitch u F G P₀ x = F y := by
  rcases t with ⟨l,rfl⟩|⟨l,rfl⟩
  · have w : mem x u := o.1 _ v _ l
    rw [stitch,if_pos w,k.fixed _ l]
  rw [stitch,if_neg l]


#print axioms reflect_many
#print axioms Many.joined
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
