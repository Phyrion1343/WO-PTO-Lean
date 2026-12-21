import OneYTruth.WeakTR.ReflectMany

/-! Represent all connected triples, including several prices on one pair. Formulas quantify only over codes for bounded label tables. -/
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

namespace Rows

def DiagramAt (u : Obj A) (T : Obj A → Obj A → Obj A → Prop) :=
  IsOrd u ∧ ∀ r x y, T r x y → mem r u ∧ mem x y ∧ Through y u

def Draw (s : Source.Model true B) (u : Obj A) (T : Obj A → Obj A → Obj A → Prop)
    (F : Obj A → Obj A) :=
  Above F u (omega A) ∧ ∀ i x y, T i x y → (language s A).edge i (F x) (F y)

def Shows (s : Source.Model true B) (T : Obj A → Obj A → Obj A → Prop) (g w : Obj A) :=
  ∀ i x y, T i x y → ∃ a b, Label g w x a ∧ Label g w y b ∧ (language s A).edge i a b

def Cost (s : Source.Model true B) (T : Obj A → Obj A → Obj A → Prop) (u w : Obj A) :=
  IsOrd w ∧ ∃ d g, SuccSet u d ∧ Total d g w ∧ Label g w u w ∧ Respects d g w ∧
    Floor d g w (omega A) ∧ Shows s T g w

theorem save (a : DiagramAt u T) (p : Draw s u T F) :
    Cost s T u (F u) := by
  obtain ⟨d,o,m⟩ := ordinal_next a.1
  have k : SuccSet u d := fun z =>
    ⟨m.2 z,fun p => p.elim (fun l => o.1 _ m.1 _ l) (fun l => l.symm ▸ m.1)⟩
  obtain ⟨v,t,b⟩ := ordinal_next p.1.ord
  obtain ⟨g,h,y⟩ := labels s (F:=F) (d:=d) p.1.defn t b.1
    (fun x j => p.1.toAsc.mono ((k _).mp j) (.inr rfl))
  refine ⟨p.1.ord,d,g,k,h,y u m.1,?_,?_,?_⟩
  · intro x z q l
    exact ⟨_,_,y _ (o.1 _ l _ q),y _ l,p.1.inc _ _ q ((k _).mp l)⟩
  · intro x z i l
    obtain ⟨w,_,t⟩ := h _ z
    rw [(t _ l).trans (t _ (y _ z)).symm]
    exact p.1.high _ ((k _).mp z)
  intro i x z q
  obtain ⟨_,xz,zu⟩ := a.2 _ _ _ q
  have zd := (k _).mpr zu
  exact ⟨_,_,y _ (o.1 _ zd _ xz),y _ zd,p.2 _ _ _ q⟩

theorem restore (a : DiagramAt u T) (p : Cost s T u w) :
    ∃ F, Draw s u T F ∧ F u = w := by
  obtain ⟨o,d,g,k,h,t,m,f,v⟩ := p
  obtain ⟨F,q,y⟩ := choose s h
  have eq := (y u ((k u).mpr (.inr rfl)) w).mp t
  refine ⟨F,⟨⟨⟨q,eq.symm ▸ o,?_⟩,?_⟩,?_⟩,eq⟩
  · intro x z b l
    obtain ⟨i,j,u₁,u₂,n⟩ := m _ _ b ((k z).mpr l)
    rw [(y _ ((k x).mpr (.inl (Through.down l a.1 b))) _).mp u₁,
        (y _ ((k z).mpr l) _).mp u₂]
    exact n
  · intro x b
    exact f _ ((k _).mpr b) _ ((y x ((k _).mpr b) _).mpr rfl)
  intro r x z b
  obtain ⟨_,xz,zu⟩ := a.2 _ _ _ b
  obtain ⟨i,j,t₁,t₂,l⟩ := v _ _ _ b
  rw [(y _ ((k _).mpr (.inl (zu.down a.1 xz))) _).mp t₁,(y _ ((k _).mpr zu) _).mp t₂]
  exact l

theorem ready (n : N) (t : DiagramAt (num A n) T) :
    ∃ w, Cost s T (num A n) w := by
  obtain ⟨F,f,k⟩ := all_points s (omega_ord A) n
  refine ⟨_,save s t (F:=F) ⟨f,?_⟩⟩
  intro i x y h
  obtain ⟨r,l,b⟩ := t.2 _ _ _ h
  exact k _ _ l b i ((omega_ord A).1 _ (full A _) _ r)

#print axioms ready
#print axioms restore

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
