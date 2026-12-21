import OneYTruth.WeakTR.PortHistoryChoice

/-! The KB order on the sum of all good history trees of the fixed scene. The least-element argument uses only the given model's dependent choice. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

def Chosen (K : Class₂ A) (a x : Obj A) := ∃ f i, Best K a f i ∧ lookup f i x

theorem chosen_def (k : WRel K) (a : Obj A) : Wide (Chosen K a) := by
  intro X Γ x w
  refine exObj s ?_
  intro Y Δ π m f h
  refine exObj s ?_
  intro Z Θ ρ n i l
  let u := h.comp (n.ground B)
  exact (best_def s (K:=K) k a u l).and
    (Defined.arithmetic s (u.entry l (w.comp ((m.trans n).ground B))))

theorem history_order (k : WRel J) (o : Ordered d K)
    (w : ∀ f, mem f b ↔ Legal J d f) : Ordered b (Ahead K) := by
  have word (f) (l : mem f b) := ((w f).mp l).1
  refine ⟨ahead_low s (K:=K) o.low,fun _ p => Ahead.irr o (word _ p),
    fun _ _ p q => Ahead.cmp s o (word _ p) (word _ q),
    fun _ _ _ p q r => Ahead.trans o (word _ p) (word _ q) (word _ r),?_⟩
  rintro a sub ⟨f,v⟩
  by_contra no
  have laws (f) (l : mem f a) := (w _).mp (sub _ l)
  have openNode (f) (l : mem f a) : ∃ g, mem g a ∧ Ahead K g f := by
    by_contra n
    exact no ⟨f,l,fun y m p => n ⟨y,m,p⟩⟩
  have stays : Persists J (Chosen K a) := by
    rintro x ⟨h,i,u,t⟩
    obtain ⟨g,m,j,y,e,q,r⟩ := openNode _ u.1
    have b₀ := (laws g m).1
    have l : mem i j := by
      rcases SetTree.Build.compare _ _ ((laws _ u.1).1.ord t) (b₀.ord q) with p|rfl|p
      · exact p
      · exact (u.2 _ m _ (.inr rfl) ⟨e,_,q,r⟩).elim
      exact (u.2 _ m _ (.inl p) ⟨e,_,q,r⟩).elim
    obtain ⟨z,c,n⟩ := next_index ((laws _ u.1).1.num t)
    obtain ⟨y',t'⟩ : Present g z := by
      rcases SetTree.Build.compare _ _ (member_ord (omega_ord _) n) (b₀.ord q) with h|rfl|h
      · exact b₀.get q h
      · exact ⟨_,q⟩
      rcases c.2 _ h with a|rfl
      · exact (SetTree.irrefl _ ((b₀.ord q).1 _ l _ a)).elim
      exact (SetTree.irrefl _ l).elim
    have agree : EqualBelow g h z := by
      intro k a
      rcases c.2 _ a with d|rfl
      · exact e k ((b₀.ord q).1 _ l _ d)
      exact e _ l
    obtain ⟨f',z',a',b',k'⟩ := least_child s o laws u.1
      (i:=z) ⟨y',g,m,agree,t'⟩ (fun h m j b => u.2 h m j (c.2 j b))
    have old := (b'.symm (laws _ a'.1).1 (laws _ u.1).1 k') _ c.1 x t
    exact ⟨z',(laws _ a'.1).2.1 _ _ _ _ c old k',f',z,a',k'⟩
  obtain ⟨x,q,_⟩ := (laws _ v).2.2
  obtain ⟨y,z,t,_,e⟩ := least_child s o laws v
    (i:=zero A) ⟨x,f,v,fun _ _ _ => id,q⟩ (fun _ _ j r => (SetTree.zero _ j r).elim)
  obtain ⟨u,h,p⟩ := (laws _ t.1).2.2
  have bad := bad_of_persists s (J:=J) (S:=Chosen K a) k
    (chosen_def s (K:=K) o.low a) stays (x:=z) ⟨y,_,t,e⟩
  exact p ((laws _ t.1).1.unique e h ▸ bad)

#print axioms history_order
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
