import OneYTruth.WeakTR.PortSingleSeam

/-! The raised rows preserve both chip depths, the owner relation, and downward ancestry. -/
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

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem exit_copy (p : Image g k i v) (tip : Exit (lookup p₀) d f l₀ i) :
    Exit (lookup p₂) e W₀ l₂ v := by
  have hit := hot.fire.payment hot.src
  have src := hot.src
  obtain ⟨_,lst,_⟩ := tight_list s src hit (jt.height_fin hot) hot.map.copies
  have input := src.input hit lst
  obtain ⟨n,t,leaf,m,y,q,c₀⟩ := tip
  obtain ⟨w,w₀,t'⟩ := input.carry_exit s hot.map hot.lab src.tree src.path src.data.single
    hot.fire.root.1 p n q
  have a := hot.map.origin s p
  have ne := hot.fire.root.1.off_exit src.data.single n
  have off := Warm.no_exit (f:=f) (x:=x) (c:=r) src n
  rw [Encodes.eq hot.ed]
  exact ⟨(kind_image s hot.map hot.lab a).mpr n,(mark_image s hot.map hot.lab a).mpr t,
    copied_leaf hot.map p leaf src.tree.ord hot.fire.1.1.1,
    (hot.cold_size s a off ne).mpr m,_,t',
    (hot.mirror s a off ne).owned (hot.map.single _) c₀ (hot.map.origin s w₀)⟩

theorem image_belongs (p : Image g k i v) (m : Belongs (lookup p₀) l₀ i y) :
    ∃ w, Image g k y w ∧ Belongs (lookup p₂) l₂ v w := by
  rw [Encodes.eq hot.ed]
  have src := hot.src
  obtain ⟨_,lst,_⟩ := tight_list s src (hot.fire.payment src) (jt.height_fin hot) hot.map.copies
  have input := src.input (hot.fire.payment src) lst
  exact input.carry_chip s hot.map hot.lab src.tree src.path src.data.single hot.fire.root.1 p m
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem packet_copy (p : Image g k i v) (m : Packet (lookup p₀) f l₀ i) :
    Packet (lookup p₂) W₀ l₂ v := by
  obtain ⟨y,a,p₀',⟨o,j,sz,t⟩,m,own⟩ := m
  obtain ⟨w,w₀,b₀⟩ := image_belongs s jt hot p p₀'
  have z := hot.map.origin s p
  have z' := hot.map.origin s w₀
  have ne := hot.fire.root.1.off_chip hot.src.data.single p₀'.chip
  have eq := Warm.chip_iff s hot.src hot.fire (hot.member z) p₀'
  by_cases l : Warm f l₀ r x i
  · obtain ⟨a',b⟩ := hot.new_size s z
    have y₀ := hot.heated s z l m b
    refine ⟨_,_,b₀,?_,b,?_⟩
    · by_cases ux : y = x
      · subst y
        obtain rfl := (show HeightAt f x a from ⟨o,_,sz,t⟩).unique hot.src.words hot.fire.2.2.1
        obtain ⟨_,q⟩ := plus s hot.ord (hot.count z)
        obtain rfl := ShiftRow.single s (hot.count z) y₀ (ShiftRow.up s q hot.ord)
        exact hot.head_height s z' q
      obtain ⟨_,b'⟩ := hot.new_size s z'
      have q : Warm f l₀ r x y := .inl ⟨eq.mp l,ux⟩
      have a₀ := hot.heated s z' q sz b'
      have le := Warm.height s hot.src hot.fire (hot.member z') q sz
      exact ⟨y₀.ord o,_,b',a₀.next s (hot.count z) y₀ t (Le.up le.2 o t.1) hot.ord⟩
    intro j' w'
    by_cases oj : IsOrd j'
    · obtain ⟨i',e⟩ := Slide.total s hot.ord (hot.count z) hot.positive oj
      rw [hot.raise_link s z l e,e.in_port s (hot.count z) hot.positive y₀]
      constructor
      · rintro ⟨_,u,v⟩
        obtain ⟨v₀,rfl⟩ := (own _ _).mp u
        exact ⟨v₀,hot.map.single _ v z'⟩
      rintro ⟨v₀,rfl⟩
      exact ⟨_,(own _ _).mpr ⟨v₀,rfl⟩,z'⟩
    exact iff_of_false (fun q => oj (q.pos hot.tab.words).2) (fun q => oj (Le.ord q.1.2 (y₀.ord o)))
  have off : ¬Cone f l₀ r x y := mt eq.mpr l
  exact ⟨_,_,b₀,⟨o,_,(hot.off_size s z' (.inl p₀'.owner) off).mpr sz,t⟩,
    (hot.cold_size s z l ne).mpr m,(hot.mirror s z l ne).owned (hot.map.single _) own z'⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem normal_copy (p : Image h k i v)
    (m : SizeAt f i a) (l : mem (zero A) a) :
    ∃ j, SizeAt W₀ v j ∧ mem (zero A) j := by
  by_cases n : i = x
  · subst i
    obtain ⟨_,a⟩ := plus s hot.ord (hot.count p)
    obtain ⟨o,_,sz,t⟩ := hot.head_height s p a
    have b₀ := a.le.down o (jt.src.owner_height hot.fire.2.2.1)
    exact ⟨_,sz,Le.down (t.2 _ b₀) (member_ord o t.1) (z_one _)⟩
  by_cases warm : Warm f l₀ r x i
  · obtain ⟨_,sz⟩ := hot.new_size s p
    have sh := hot.heated s p warm m sz
    exact ⟨_,sz,(ShiftRow.lt s (hot.count p) (.inl ⟨hot.positive,rfl⟩) sh).mpr l⟩
  exact ⟨_,(hot.cold_size s p warm n).mpr m,l⟩

theorem hot_point (n : mem v e) : Point (lookup p₂) e W₀ l₂ v := by
  obtain ⟨_,p⟩ := (hot.map.pos.onto _).mp n
  obtain ⟨_,_,rfl,_,m,_⟩ := (hot.map.tiles _).mp (hot.map.pos.domain.domain p)
  have q := hot.map.origin s p
  rcases hot.src.points _ (hot.old m) with ⟨a,_,z,t⟩|⟨a,_⟩|a|a
  · exact .inl ⟨(kind_image s hot.map hot.lab q).mpr a,normal_copy s jt hot q z t⟩
  · exact (tag₀₁ A (pair_split ((jt.src.ordinary (.inr a)).unique hot.src.data.single a)).2).elim
  · exact .inr (.inr (.inl (packet_copy s jt hot p a)))
  exact .inr (.inr (.inr (exit_copy s jt hot p a)))
end

section
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
theorem ordinary_meets (p : Image h k i v) (ord : Ordinary l₀ i) (q : Link W₀ j v w) :
    Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
  obtain ⟨l,m,_⟩ := (hot.map.eq _ _ _).mp p
  rcases hot.origins s p ord q with ⟨a,y,rt,b₀,t⟩|⟨rfl,k',n,t⟩
  · have d₀ := hot.src.targets.target b₀
    have pt := bottom_copies s hot.src.tree hot.map hot.fire.1.1.1
      (hot.src.path _ _ _ (hot.fire.payment hot.src))
    refine ⟨?_,?_,(kind_image s hot.map hot.lab t).mpr (jt.src.ordinary d₀)⟩
    · rw [Encodes.eq hot.ed]
      exact pt.path s l m (hot.src.path _ _ _ b₀) p t
    intro z pos u₀
    obtain ⟨_,g,h₀,d⟩ := lower_origin s hot p rt u₀ (q.pos hot.tab.words).2 pos
    exact (hot.path s p ord (lower_path hot.src h₀ d b₀) g t).1
  refine ⟨seam_path s hot p t n,?_,(kind_image s hot.map hot.lab t).mpr hot.fire.owner⟩
  intro z pos u₀
  obtain ⟨_,u₁⟩ := plus s hot.ord (hot.count p)
  have r := ((hot.head_place s p u₁).mp (link_place q)).2
  exact .edge (hot.head_down s p n t pos u₁ (u₁.ord.1 _ r _ u₀))
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem hot_meets (p : Link W₀ j v w) :
    Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
  have n := hot.tab.full.domain p.choose_spec.1
  have ord (o : Ordinary l₂ v) :
      Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
    obtain ⟨_,_,_,_,q⟩ := hot.map.all s n
    exact ordinary_meets s hot jt q ((hot.ord_copy s q).mp o) p
  rcases hot_point s jt hot n with ⟨c,_⟩|⟨c,_⟩|⟨_,_,a,b,_,t⟩|⟨_,_,_,_,_,a,t⟩
  · exact ord (.inl c)
  · exact ord (.inr c)
  · obtain ⟨_,rfl⟩ := (t _ _).mp p
    refine ⟨?_,owned_meets t b.1 p,a.owner⟩
    rcases a with ⟨_,u,_⟩|⟨_,_,u,_,v,_⟩
    · exact .edge u
    exact (Trace.edge u).trans (.edge v)
  obtain ⟨_,rfl⟩ := (t _ _).mp p
  refine ⟨?_,owned_meets t (numeral_ord _ _) p,a.owner⟩
  obtain ⟨_,u,_,_,v,_,q,_⟩ := a
  exact (Trace.edge u).trans ((Trace.edge v).trans (.edge q))
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
