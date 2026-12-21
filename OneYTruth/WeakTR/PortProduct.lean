import OneYTruth.WeakTR.PortType

/-! The lexicographic product in §2.3. Its zero row is the original order, as an initial segment. -/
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

noncomputable abbrev zero (A : Numbers B) := num A A.raw.zero

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem zero_ord (A : Numbers B) : IsOrd (zero A) :=
  member_ord (omega_ord _) (full _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem at_zero (h : IsOrd x) : zero A = x ∨ mem (zero A) x := by
  rcases SetTree.Build.compare _ _ (zero_ord A) h with l|l|l
  · exact .inr l
  · exact .inl l
  exact (SetTree.zero _ _ l).elim

def Row (a b z : Obj A) := ∃ i j, z = pair i j ∧ mem i a ∧ mem j b

def Precedes (x y : Obj A) := ∃ i j a b, x = pair i j ∧ y = pair a b ∧ lowers a b i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem pair_before : Precedes (pair i j) (pair a b) ↔ lowers a b i j := by
  refine ⟨?_,fun u => ⟨_,_,_,_,rfl,rfl,u⟩⟩
  rintro ⟨_,_,_,_,h,k,l⟩
  obtain ⟨rfl,rfl⟩ := pair_split h
  obtain ⟨rfl,rfl⟩ := pair_split k
  exact l

theorem before_low (A : Numbers B) : WRel (@Precedes N R O B A) := by
  intro X Γ x y u v
  refine exObj s ?_
  intro Y Δ π m i h
  refine exObj s ?_
  intro Z Θ ρ n j l
  refine exObj s ?_
  intro T Ξ σ k a q
  refine exObj s ?_
  intro W Φ τ p b t
  let c := n.trans (k.trans p)
  let i₀ := h.comp (c.ground B)
  let j₀ := l.comp ((k.trans p).ground B)
  let a₀ := q.comp (p.ground B)
  let d := (m.trans c).ground B
  exact Defined.arithmetic s (((u.comp d).eq (i₀.pair j₀)).and
    (((v.comp d).eq (a₀.pair t)).and ((i₀.mem a₀).or ((i₀.eq a₀).and (j₀.mem t)))))

theorem rows (a b : Obj A) : ∃ d, ∀ z, mem z d ↔ Row a b z := by
  obtain ⟨t,r⟩ := SetTree.product_bound a b
  have p : Wide (Row a b) := by
    intro X Γ z h
    refine exObj s ?_
    intro Y Δ π m i l
    refine exObj s ?_
    intro Z Θ ρ n j k
    let u := l.comp (n.ground B)
    exact Defined.arithmetic s (((h.comp ((m.trans n).ground B)).eq (u.pair k)).and
      ((u.mem (.const _ a)).and (k.mem (.const _ b))))
  obtain ⟨e,h⟩ := Wide.separate s (P:=Row a b) p t
  refine ⟨e,fun z => (h _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,rfl,u,v⟩
  exact r _ _ u v

theorem ordered_product (o : IsOrd a) (u : IsOrd b) (h : ∀ z, mem z d ↔ Row a b z) :
    Ordered d Precedes := by
  refine ⟨before_low s A,?_,?_,?_,?_⟩
  · intro x l m
    obtain ⟨i,j,rfl,_,_⟩ := (h x).mp l
    exact (pair_before.mp m).elim (SetTree.irrefl _) (fun p => SetTree.irrefl _ p.2)
  · intro x y l m
    obtain ⟨i,j,rfl,k,r⟩ := (h x).mp l
    obtain ⟨i',j',rfl,k',r'⟩ := (h y).mp m
    rw [pair_before,pair_before]
    rcases SetTree.Build.compare _ _ (member_ord o k) (member_ord o k') with p|rfl|p
    · exact .inl (.inl p)
    · rcases SetTree.Build.compare _ _ (member_ord u r) (member_ord u r') with p|rfl|p
      · exact .inl (.inr ⟨rfl,p⟩)
      · exact .inr (.inl rfl)
      exact .inr (.inr (.inr ⟨rfl,p⟩))
    exact .inr (.inr (.inl p))
  · intro x y z l m n q t
    obtain ⟨i,j,rfl,_,_⟩ := (h x).mp l
    obtain ⟨i',j',rfl,_,_⟩ := (h y).mp m
    obtain ⟨i'',j'',rfl,k,r⟩ := (h z).mp n
    rw [pair_before] at q t ⊢
    rcases q with p|⟨rfl,p⟩ <;> rcases t with q|⟨rfl,q⟩
    · exact .inl ((member_ord o k).1 _ q _ p)
    · exact .inl p
    · exact .inl q
    exact .inr ⟨rfl,(member_ord u r).1 _ q _ p⟩
  intro z l v
  obtain ⟨x,m⟩ := v
  obtain ⟨i,j,rfl,k,r⟩ := (h _).mp (l _ m)
  let P (x : Obj A) := mem x z
  let E (x y : Obj A) := x = y
  have p : Wide P := fun x => Defined.arithmetic s (x.mem (.const _ z))
  have w : WRel E := fun x y => Defined.arithmetic s (x.eq y)
  obtain ⟨x,i,j,g,rfl,_,_,e⟩ := lex_min s (S:=P) (D:=E) p w
    ⟨_,i,j,m,rfl,member_ord o k,member_ord u r⟩
  refine ⟨_,g,?_⟩
  intro y t f
  obtain ⟨a',b',rfl,_,y⟩ := (h _).mp (l _ t)
  exact e _ _ _ t rfl (member_ord u y) (pair_before.mp f)

#print axioms ordered_product
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
