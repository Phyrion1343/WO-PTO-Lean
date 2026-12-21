import OneYTruth.WeakTR.PortSingleStock

/-! A receipt closes after its whole subtree. Transport all surviving receipts through a simultaneous copy. -/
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

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.separate (low : WRel D) (v : D i x) (w : D j y)
    (p : Receipt ht₀ M ι₀ K x a e m) (q : Receipt ht₀ M ι₀ K y b g m')
    (l : mem x y) : Le e y ∨ Le g a := by
  have o := mt₀.visible w
  rcases SetTree.Build.compare _ _ p.limit o with t|t|t
  · exact .inl (.inl t)
  · exact .inl (.inr t)
  have u := mt₀.avoids s low w p ((mt₀.ends v).2.1) t
  right
  rcases SetTree.Build.compare _ _ q.limit p.begin_ord with r|r|r
  · exact .inl r
  · exact .inr r
  exact (SetTree.irrefl _ (p.fence l u p.within (q.span u r))).elim

theorem Matches.disjoint (low : WRel D) (v : D i x) (w : D j y)
    (p : Receipt ht₀ M ι₀ K x a e m) (q : Receipt ht₀ M ι₀ K y b g m')
    (l : x ≠ y) : Le e b ∨ Le g a := by
  rcases SetTree.Build.compare _ _ (mt₀.visible v) (mt₀.visible w) with t|t|t
  · exact (mt₀.separate s low v w p q t).imp_left (fun h => .inl (h.up q.begin_ord q.bounds.1))
  · exact (l t).elim
  exact (mt₀.separate s low w v q p t).symm.imp_right (fun h => .inl (h.up p.begin_ord p.bounds.1))

omit mt₀
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.apart (low : WRel D) (p : Filed J x a e) (q : Filed J y b g) (l : x ≠ y) :
    Le e b ∨ Le g a := by
  obtain ⟨_,_,v,_,r,_⟩ := bd.stock.ticket p
  obtain ⟨_,_,w,_,t,_⟩ := bd.stock.ticket q
  exact bd.mt.disjoint s low v w r t l

theorem Board.last_mark (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (q : Filed J y b g) (l : x ≠ y) : Le g a := by
  obtain ⟨_,_,_,_,t,_⟩ := bd.stock.ticket q
  exact (bd.apart s low p q l).resolve_left (fun h => opposite t.begin_ord h t.within)
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.clean (low : WRel D) (p : D u v) (last : Register.Later v (width ht₀ A M ι₀)) :
    Bare d p₀ l₀ u := by
  have n := (bd.mt.ends p).1
  refine ⟨⟨n,?_⟩,?_⟩
  · intro i h
    obtain ⟨_,q⟩ := bd.mt.all _ h
    exact (last.2 _ (bd.mt.ends q).2.2).imp (bd.mt.order q p).mpr (fun t => bd.mt.inj (t ▸ q) p)
  intro i t
  have l := t.inside n bd.mt.frm.tree.inside
  obtain ⟨x,q⟩ := bd.mt.all _ l
  obtain ⟨_,f⟩ := bd.mt.frm.mark l
  refine bd.stock.clear q f ?_
  intro a e k
  obtain ⟨_,_,_,_,r,_⟩ := bd.stock.ticket k
  have g := bd.mt.before s low p r ((bd.mt.ends q).2.1) ((bd.mt.ground_iff s low q p).mp t)
  exact opposite (bd.mt.visible p) (last.2 _ r.within) g

theorem Board.expose (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀)) :
    ∃ i m, D i x ∧ Exposed d p₀ l₀ i m ∧ Receipt ht₀ M ι₀ K x a (width ht₀ A M ι₀) m ∧
      ∀ i y, D i y → mem y a := by
  obtain ⟨i,m,v,t,h,_⟩ := bd.stock.ticket p
  have n := (bd.mt.ends v).1
  have ord := bd.mt.frm.tree.ord
  have z : mem (zero A) d := by
    rcases at_zero (member_ord ord n) with rfl|r
    · exact n
    exact ord.1 _ n _ r
  obtain ⟨u,last⟩ := precedes bd.mt.frm.size z
  obtain ⟨y,w⟩ := bd.mt.all _ last.1
  have b := (bd.mt.ends v).2.1
  refine ⟨i,m,v,⟨⟨u,last,?_⟩,t,h.cost.2,?_⟩,h,
    fun _ _ l => bd.mt.avoids s low l h b (bd.mt.ends l).2.2⟩
  · rcases last.2 _ n with r|rfl
    · exact (bd.mt.ground_iff s low v w).mpr (h.span ((bd.mt.order v w).mp r) (bd.mt.ends w).2.2)
    exact .refl _ _
  intro j tr ne
  have r := tr.inside n bd.mt.frm.tree.inside
  obtain ⟨y,q⟩ := bd.mt.all _ r
  obtain ⟨_,g⟩ := bd.mt.frm.mark r
  refine bd.stock.clear q g ?_
  intro b e k
  obtain ⟨_,_,_,_,w,_⟩ := bd.stock.ticket k
  have o := (bd.mt.ground_iff s low q v).mp tr
  have l := bd.mt.before s low v w ((bd.mt.ends q).2.1) o
  have le := bd.last_mark s low p k (fun c => ne (bd.mt.inj q (c ▸ v)))
  have q₁ := le.down h.begin_ord w.bounds.2.1
  exact SetTree.irrefl _ (w.fence ((o.le ht₀ (bd.mt.ends v).2.2).resolve_right
    (fun c => ne (bd.mt.inj (c ▸ q) v))) l h.within (h.span h.bounds.1 h.bounds.2.1)
    |> fun r => h.begin_ord.1 _ q₁ _ r)
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.safe_cut (low : WRel D) (cut : D x x')
    (free : ∀ i, Trace (lookup p₀) x i → i ≠ x → MarkAt l₀ i (zero A))
    (p : Filed J y a e) (l : mem y x') : Le e x' := by
  obtain ⟨i,m,v,g,t,_⟩ := bd.stock.ticket p
  rcases SetTree.Build.compare _ _ t.limit (bd.mt.visible cut) with q|q|q
  · exact .inl q
  · exact .inr q
  have k := (bd.mt.ground_iff s low v cut).mpr (t.span l q)
  have ne : i ≠ x := fun r => SetTree.irrefl _ (r ▸ (bd.mt.order v cut).mpr l)
  obtain rfl := g.unique bd.mt.frm.data.single (free _ k ne)
  exact (SetTree.irrefl _ t.cost.2).elim

theorem Board.prune (low : WRel D) (last : D u u')
    (tip : Register.Later u' (width ht₀ A M ι₀)) :
    Stock ht₀ M ι₀ K (Trim D u) J l₀ u' := by
  have t := bd.clean s low last tip
  refine ⟨bd.stock.single,?_,fun h => bd.stock.charge h.2,?_⟩
  · intro y z k
    obtain ⟨a,e,i,m,rfl,v,h,r,_⟩ := bd.stock.read k
    have l : mem i u := by
      rcases t.1.2 _ (bd.mt.ends v).1 with l|rfl
      · exact l
      obtain rfl := h.unique bd.mt.frm.data.single t.empty
      exact (SetTree.irrefl _ r.cost.2).elim
    exact ⟨_,_,_,_,rfl,⟨l,v⟩,h,r,bd.safe_cut s low last (fun _ t' _ => t.2 _ t') k
      ((bd.mt.order v last).mp l)⟩
  intro y l n
  rcases bd.stock.cover l ((numeral_ord _ _).1 _ tip.1 _ n) with ⟨i,h⟩|h
  · exact .inl ⟨_,(bd.mt.order h last).mpr n,h⟩
  exact .inr h
end

section
structure Shipment (M : ℕ) (ι ι' : N) (K D J : Class₂ A)
    (l l' x u x' u' c a r b g e h b' g' e' h' : Obj A) : Prop where
  stock : Stock ht₀ M ι K (Trim D u) J l u'
  win : BlockMap D x u x' u'
  mv : Motion ht₀ M ι ι' a r x' u' c
  reg : RegularCut ht₀ M ι a r x'
  sm : AddressMap x u c b g e h
  lg : AddressMap x' u' c b' g' e' h'
  start : Le (slot A 3) x'
  closed : ∀ {y t v}, Filed J y t v → mem y x' → Le v x'
  mark : ∀ {i k y m}, Image g k i y → MarkAt l i m → MarkAt l' y m
  single : Single (lookup l')

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h')
include sh

omit s [Nonempty R] [Nonempty O] in
theorem Shipment.tile (p : Filed J y t v) (q : Image g' k y y') :
    ∃ t₁ v', Filed (Sent ht₀ M ι₀ J g') y' t₁ v' ∧
      CopyTo ht₀ M ι₀ k t t₁ ∧ CopyTo ht₀ M ι₀ k v v' := by
  obtain ⟨_,_,_,_,r,l⟩ := sh.stock.ticket p
  have z := (sh.lg.coordinates q).1
  obtain ⟨_,i⟩ := sh.mv.take (.inl (l.down sh.lg.ord r.bounds.2.1)) z
  obtain ⟨_,j⟩ := sh.mv.take l z
  exact ⟨_,_,⟨_,_,_,_,_,_,q,p,i,j,rfl⟩,i,j⟩

theorem Shipment.send (t₀ : Image g' k y y') (p : Filed J y t v) (r₀ : Receipt ht₀ M ι₀ K y t v m)
    (l : Le v u') (i : CopyTo ht₀ M ι₀ k t t₁) (j : CopyTo ht₀ M ι₀ k v v') :
    Receipt ht₀ M ι₁ K y' t₁ v' m := by
  have q := (sh.mv.render s sh.lg).2 _ _ _ (sh.lg.origin s t₀)
  have h := sh.lg.coordinates t₀
  rcases h.2.2 with rfl|n
  · obtain rfl := q.first
    obtain rfl := i.first
    obtain rfl := j.first
    exact r₀.hold sh.mv.extent.2.1 l
  exact r₀.move sh.mv sh.reg (n.up r₀.begin_ord r₀.bounds.1) l h.1 q i j (sh.mv.strict i j r₀.bounds.2.1)
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h')
include sh

theorem Shipment.hidden (p : HiddenAt J y) (v : Image g' k y z) :
    HiddenAt (Sent ht₀ M ι₀ J g') z := by
  obtain ⟨w,t,n,g₀,l,r₀⟩ := p
  obtain ⟨_,_,_,_,q,r⟩ := sh.stock.ticket g₀
  have h₀ := sh.lg.coordinates v
  have wn := r.down sh.lg.ord (q.limit.1 _ q.bounds.2.1 _ q.bounds.1)
  have cut : k = zero A ∨ Le x' w := by
    rcases h₀.2.2 with k|n'
    · exact .inl k
    rcases SetTree.Build.compare _ _ (member_ord sh.lg.ord sh.lg.first)
        (member_ord sh.lg.ord wn) with d|d|d
    · exact .inr (.inl d)
    · exact .inr (.inr d)
    exact (opposite (member_ord sh.lg.ord h₀.2.1) n'
      ((sh.closed g₀ d).down (member_ord sh.lg.ord sh.lg.first) r₀)).elim
  obtain ⟨_,a₀,_⟩ := sh.lg.total h₀.1 wn cut
  obtain ⟨_,_,a₁,b₁,c₁⟩ := sh.tile g₀ a₀
  have mv := (sh.mv.render s sh.lg).2 _ _ _ (sh.lg.origin s v)
  exact ⟨_,_,_,a₁,sh.mv.incl b₁ mv l,sh.mv.strict mv c₁ r₀⟩

theorem Shipment.receive (has : ∀ i, mem i u → ∃ m, MarkAt l₀ i m) :
    Stock ht₀ M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ J g') l₁ (width ht₀ A M ι₁) := by
  refine ⟨sent_single sh.stock.single sh.lg,?_,?_,?_⟩
  · rintro y t ⟨_,_,_,_,_,_,tile,p,l,n,rfl⟩
    obtain ⟨_,_,⟨q,v⟩,m₀,r,t⟩ := sh.stock.ticket p
    obtain ⟨_,i₀,j₀⟩ := Twin.preimage sh.sm sh.lg sh.win v q tile
    have a₀ := sh.send s tile p r t l n
    exact ⟨_,_,_,_,rfl,j₀,sh.mark i₀ m₀,a₀,a₀.bounds.2.2⟩
  · rintro i y m ⟨k,a₀,b₀,l,n,v⟩ t z
    have q := (sh.sm.coordinates l).2.1
    obtain ⟨_,m₀⟩ := has _ q
    obtain rfl := t.unique sh.single (sh.mark l m₀)
    obtain ⟨_,_,a₁⟩ := sh.stock.opened ⟨q,v⟩ m₀ z
    obtain ⟨_,_,a₂,_⟩ := sh.tile a₁ n
    exact ⟨_,a₂⟩
  intro z l t
  obtain ⟨_,p⟩ := (sh.lg.pos.onto z).mp ((sh.mv.render s sh.lg).1.symm ▸ t)
  obtain ⟨k,y,rfl,_,n,q⟩ := (sh.lg.tiles _).mp (sh.lg.pos.domain.domain p)
  have j₀ : Le (slot A 3) y := by
    rcases q with rfl|b₀
    · obtain rfl := sh.lg.pos.domain.single p (sh.lg.initial s n)
      exact l
    exact sh.start.chain b₀ (member_ord sh.lg.ord n)
  rcases sh.stock.cover j₀ n with ⟨i,m₀,v⟩|b₀
  · obtain ⟨_,_,b₁⟩ := Twin.preimage sh.sm sh.lg sh.win v m₀ p
    exact .inl ⟨_,b₁⟩
  exact .inr (sh.hidden s b₀ p)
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
