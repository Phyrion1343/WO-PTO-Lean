import OneYTruth.WeakTR.PortSingleHidden

/-! Keep exactly the proper prefix and attach the new receipt to its physical parent. -/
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
def NextMatch (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (ι : N) (D : Class₂ A) (z : Obj A) :=
  ∃ d p f l, z = Diagram d p f l ∧ Matches ht₀ M ι D d p f l

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

omit s [Nonempty R] [Nonempty O] in
theorem Matches.trim (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u')
    (tgt : Frame u p₁ W₀ l₁) (ed : Exact (lookup p₀) u p₁)
    (wd : Exact (lookup f) u W₀)
    (labs : ∀ i t, mem i u → Kind l₀ i t → Kind l₁ i t) :
    Matches ht₀ M ι₁ (Trim D u) u p₁ W₀ l₁ := by
  have n := (mt₀.ends p).1
  have o := member_ord mt₀.frm.tree.ord n
  have prev {i x} (h : Trim D u i x) := (mt₀.order h.2 p).mp h.1
  refine ⟨tgt,fun _ _ _ h l => mt₀.single h.2 l.2,
    fun h => ⟨h.1,(mt₀.ends h.2).2.1,fr.kept (prev h)⟩,?_,
    fun h l => mt₀.order h.2 l.2,?_,?_⟩
  · intro i h
    obtain ⟨_,q⟩ := mt₀.all _ (mt₀.frm.tree.ord.1 _ n _ h)
    exact ⟨_,h,q⟩
  · intro i x y h
    rw [← fr.leg (prev h),mt₀.bottom h.2]
    have same (j) : lookup p₁ i j ↔ lookup p₀ i j :=
      ed.get.trans (and_iff_right h.1)
    constructor
    · rintro (⟨q,rfl⟩|⟨j,q,d⟩)
      · exact .inl ⟨fun j l => q j ((same _).mp l),rfl⟩
      exact .inr ⟨_,(same _).mpr q,o.1 _ h.1 _ (mt₀.frm.tree.back (mt₀.ends h.2).1 q),d⟩
    rintro (⟨q,rfl⟩|⟨j,q,_,d⟩)
    · exact .inl ⟨fun j l => q j ((same _).mpr l),rfl⟩
    exact .inr ⟨_,(same _).mp q,d⟩
  intro i x h
  obtain ⟨_,_,_,z,b,t,a,q⟩ := mt₀.rows h.2
  have lab := fun k => labs i k h.1
  refine ⟨_,_,_,wd.get.mpr ⟨h.1,z⟩,b,fr.stats (prev h) t,?_,?_⟩
  · exact a.imp (fun p => ⟨p.1.imp (lab _) (lab _),p.2⟩)
      (fun p => ⟨Or.imp (lab _) (lab _) p.1,p.2⟩)
  intro r y v
  rcases q _ _ v with ⟨a,b,c,d⟩|⟨j,w,_,rfl,n,r₀,d⟩
  · exact .inl ⟨a,b,c,d⟩
  exact .inr ⟨_,_,_,rfl,⟨o.1 _ h.1 _ (mt₀.frm.prior _ _ _ ⟨_,z,v⟩).2,n⟩,r₀,(fr.leg (prev h)).mp d⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.erase (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u') (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A) :
    ∃ z, SingleMove (Diagram d p₀ f l₀) z ∧ Erase p₀ f l₀ u z ∧
      NextMatch ht₀ M ι₁ (Trim D u) z := by
  obtain ⟨_,⟨_,_,_,rfl,a,b,c⟩,k⟩ := mt₀.frm.erase s tip.1.1
  have e : Erase p₀ f l₀ u _ := ⟨_,_,_,rfl,a,b,c⟩
  refine ⟨_,⟨k,_,_,_,_,rfl,mt₀.frm,.inr ⟨_,tip,ne,.inl e⟩⟩,e,
    _,_,_,_,rfl,mt₀.trim p fr (Framed.unpack.mp k) a b ?_⟩
  rintro i t l ⟨_,h⟩
  exact ⟨_,c.get.mpr ⟨l,h⟩⟩

theorem Matches.delta (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u') (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
    (ord : Ordinary l₀ u) (hit : Link f (tag₁ A) u (zero A)) (m₀ : IsOrd m) :
    ∃ z, SingleMove (Diagram d p₀ f l₀) z ∧ Delta p₀ f l₀ u m z ∧
      NextMatch ht₀ M ι₁ (Trim D u) z := by
  obtain ⟨_,⟨_,_,_,rfl,a,b,c⟩,k⟩ := mt₀.frm.delta s tip.1.1 m
  have e : Delta p₀ f l₀ u m _ := ⟨_,_,_,rfl,a,b,c⟩
  exact ⟨_,⟨k,_,_,_,_,rfl,mt₀.frm,.inr ⟨_,tip,ne,.inr (.inr (.inr ⟨ord,hit,_,m₀,e⟩))⟩⟩,
    e,_,_,_,_,rfl,mt₀.trim p fr (Framed.unpack.mp k) a b (fun _ _ q => DeltaLabels.kind c q)⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.install (low : WRel D) (last : D u u')
    (fr : Frozen ht₀ M ι₀ ι₁ u') (ed : lookup p₀ u i) (host : D i x)
    (lab : DeltaLabels p₀ l₀ u m l₁) (tgt : Frame u p₁ W₀ l₁)
    (p : Receipt ht₀ M ι₁ K x u' (width ht₀ A M ι₁) m) :
    Stock ht₀ M ι₁ K (Trim D u) (Refile J x u' (width ht₀ A M ι₁)) l₁ (width ht₀ A M ι₁) := by
  have old := bd.prune s low last fr.fin
  have tip := bd.clean s low last fr.fin
  have n := bd.mt.frm.tree.back tip.1.1 ed
  have prev := tip.parent ed
  have now : MarkAt l₁ i m := by
    obtain ⟨_,t⟩ := prev
    exact ⟨_,lab.get.mpr ⟨n,_,_,t,.inl ⟨ed,rfl⟩⟩⟩
  have keep : ∀ {j w}, mem j u → j ≠ i → MarkAt l₀ j w → MarkAt l₁ j w := by
    rintro j w h ne ⟨_,t⟩
    exact ⟨_,lab.get.mpr ⟨h,_,_,t,.inr ⟨fun r => ne (bd.mt.frm.tree.single r ed),rfl⟩⟩⟩
  have gap : ∀ {y t e}, Filed J y t e → y ≠ x := by
    rintro y t e k rfl
    obtain ⟨j,w,q,l,r,_⟩ := bd.stock.ticket k
    obtain rfl := bd.mt.inj q host
    obtain rfl := l.unique bd.mt.frm.data.single prev
    exact SetTree.irrefl _ r.cost.2
  have o := numeral_ord A ((widthNo ht₀ M).app ι₁)
  refine ⟨refile_single bd.stock.single,?_,?_,?_⟩
  · rintro y z (⟨rfl,_,rfl⟩|⟨ne,k⟩)
    · exact ⟨_,_,_,_,rfl,⟨n,host⟩,now,p,.inr rfl⟩
    obtain ⟨_,_,_,_,rfl,q,j,r,l⟩ := old.read k
    exact ⟨_,_,_,_,rfl,q,keep q.1 (fun b => ne (bd.mt.single (b ▸ q.2) host)) j,
      r.hold fr l,l.chain fr.bound o⟩
  · intro j y w q k r
    by_cases b : j = i
    · subst j
      obtain rfl := bd.mt.single q.2 host
      exact ⟨_,.inl ⟨rfl,p.bounds.2.1,rfl⟩⟩
    obtain ⟨_,s₀⟩ := bd.mt.frm.mark (bd.mt.ends q.2).1
    obtain rfl := k.unique tgt.data.single (keep q.1 b s₀)
    obtain ⟨_,_,k⟩ := old.opened q s₀ r
    exact ⟨_,.inr ⟨gap k,k⟩⟩
  intro y l q
  rcases SetTree.Build.compare _ _ (member_ord o q) p.begin_ord with r|r|r
  · rcases old.cover l r with b|⟨_,_,_,k,n',r'⟩
    · exact .inl b
    exact .inr ⟨_,_,_,.inr ⟨gap k,k⟩,n',r'⟩
  · exact .inr ⟨_,_,_,.inl ⟨rfl,p.bounds.2.1,rfl⟩,.inr r.symm,q⟩
  exact .inr ⟨_,_,_,.inl ⟨rfl,p.bounds.2.1,rfl⟩,.inl r,q⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.batch (low : WRel D) (cut : D x x') (last : D u u')
    (path : Trace (lookup p₀) u x) (mv : Motion ht₀ M ι₀ ι₁ a r x' u' c)
    (reg : RegularCut ht₀ M ι₀ a r x')
    (sm : AddressMap x u c b g e h) (lg : AddressMap x' u' c b' g' e' h')
    (mt : NextMatch ht₀ M ι₁ (Twin D g g') (Diagram e p₁ W₀ l₁))
    (lab : Labels l₀ g e l₁) :
    Board (ht₀:=ht₀) M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ J g') e p₁ W₀ l₁ := by
  obtain ⟨_,_,_,_,eq,v⟩ := mt
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h' :=
    ⟨bd.mt,low,cut,last,mv,sm,lg⟩
  have br := bd.clean s low last mv.fin
  have sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h' := by
    refine ⟨bd.prune s low last mv.fin,jt.win,mv,reg,sm,lg,(bd.mt.ends cut).2.1,
      fun p => bd.safe_cut s low cut (fun _ t _ => br.2 _ (path.trans t)) p,?_,v.frm.data.single⟩
    rintro i k y m t ⟨_,l⟩
    exact ⟨_,lab.get.mpr ⟨sm.bound s (sm.origin s t),_,_,t,l⟩⟩
  exact ⟨v,sh.receive s (fun _ n => bd.mt.frm.mark (bd.mt.frm.tree.ord.1 _ br.1.1 _ n))⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
omit s [Nonempty R] [Nonempty O] in
theorem Stock.kept (p : Stock ht₀ M ι₀ K D J l₀ u)
    (fr : Frozen ht₀ M ι₀ ι₁ u)
    (labels : ∀ {i x m}, D i x → (MarkAt l₀ i m ↔ MarkAt l₁ i m)) :
    Stock ht₀ M ι₁ K D J l₁ u := by
  refine ⟨p.single,?_,fun d t => p.charge d ((labels d).mpr t),p.cover⟩
  intro x y t
  obtain ⟨_,_,_,_,rfl,d,q,v,l⟩ := p.read t
  exact ⟨_,_,_,_,rfl,d,(labels d).mp q,v.hold fr l,l⟩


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
