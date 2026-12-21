import OneYTruth.WeakTR.PortRowCapacity

/-! §6.1. Admission of the ordinary columns. All non-ordinary columns are checked by their actual owners. -/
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

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

def Admitted (d p f l u : Obj A) :=
  Point (lookup p) d f l u ∧
    ∀ j v, Link f j u v → mem v u ∧ Meets f j u v ∧ Trace (lookup p) u v ∧
      ∃ r, Capacity f l v r ∧ Le j r
open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

variable (tab : Tables e p₁ f' l₁) (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (line : RowLinks D b homes tickets f l₀ f')

variable (szs : RowSizes D b bound homes reds tickets f l₀ f' l₁)
    (ob : IsOrd bound) (large : mem cap bound) (positive : mem (zero A) b)

include src rows bill bank₀ next₀ au szs ob large positive

omit rows in
theorem RowSizes.ordinary (p : D u y) (q : Ordinary l₀ y) :
    Point (lookup p₁) e f' l₁ u := by
  obtain ⟨r,t,w⟩ := szs p q
  have n := (au.spine.ends p).2
  by_cases h : mem y homes
  · by_cases k : mem y reds
    · obtain ⟨m,z⟩ := r k
      exact .inr (.inl ⟨m,_,z,ob.1 _ large _ ((first_le bank₀.base positive).up
        bank₀.cap bank₀.start)⟩)
    obtain ⟨m,z⟩ := t ⟨h,k⟩
    obtain ⟨_,l,a⟩ := (src.points y n).positive
    have pl := SizeAt.place l ⟨a,.inr rfl⟩
    obtain ⟨_,b⟩ := bill.1.coord h pl bank₀.base (pl.ord src.words)
    have v := bill.1.at_end bank₀ next₀ h pl b
    exact .inl ⟨m,_,z _ _ l b,v.pos s src bill.1 bank₀ next₀ h pl⟩
  obtain ⟨l,m⟩ := w h
  rcases src.points _ n with ⟨a,_,z,k⟩|⟨a,_,z,k⟩|⟨_,_,a,_⟩|⟨a,_⟩
  · exact .inl ⟨l _ a,_,m _ z,k⟩
  · exact .inr (.inl ⟨l _ a,_,m _ z,k⟩)
  · exact (Ordinary.off_chip src.data.single q a.chip rfl).elim
  exact (Ordinary.off_exit src.data.single q a rfl).elim

include tab line

theorem RowLinks.admitted (p : D u y) (q : Ordinary l₀ y) : Admitted e p₁ f' l₁ u := by
  refine ⟨szs.ordinary s src bill bank₀ next₀ au ob large positive p q,?_⟩
  intro j v r
  obtain ⟨_,_,l,k,t⟩ := (line p q).mp r
  exact ⟨(au.spine.lt t p).mpr (src.prior _ _ _ l).2,
    line.meets s src rows bill bank₀ next₀ tab au p q r,
    au.spine.down s tab.tree src.tree p t (src.path _ _ _ l),
    szs.fits s src rows bill bank₀ next₀ ob large t q l k⟩

omit src rows bill bank₀ next₀ au szs ob large positive line in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem admitted_frame (a : ∀ i, mem i e → Admitted e p₁ f' l₁ i) :
    Frame e p₁ f' l₁ := by
  have dom {j u v} (p : Link f' j u v) := tab.full.domain (Exists.choose_spec p).1
  exact ⟨tab.size,tab.edges,tab.tree,tab.full,tab.data,tab.words,
    fun _ _ _ q => ⟨dom q,((a _ (dom q)).2 _ _ q).1⟩,
    fun _ _ _ q => ((a _ (dom q)).2 _ _ q).2.1,
    fun _ _ _ q => ((a _ (dom q)).2 _ _ q).2.2.1,
    fun _ _ _ q => ((a _ (dom q)).2 _ _ q).2.2.2,
    fun i n => (a i n).1⟩

#print axioms RowLinks.admitted
#print axioms admitted_frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
