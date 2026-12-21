import OneYTruth.WeakTR.PortSingleSiblings

/-! A least bad continuation permits only a single copy when the exposed tail belongs to the root. -/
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

theorem Matches.stay (ex : Exposed d p₀ l₀ x m) (l : mem m' m)
    (fr : Frozen ht₀ M ι₀ ι₁ u') (bound : ∀ i j, D i j → mem j u') :
    ∃ l', SingleMove (Diagram d p₀ f l₀) (Diagram d p₀ f l') ∧
      Matches ht₀ M ι₁ D d p₀ f l' ∧ MarkAt l' x m' ∧
      ∀ i v, i ≠ x → MarkAt l₀ i v → MarkAt l' i v := by
  obtain ⟨l',e,h,g⟩ := single_split s mt₀.frm ex l
  have same : ∀ i t, mem i d → Kind l₀ i t → Kind l' i t := by
    rintro i t p ⟨b,k⟩
    by_cases w : i = x
    · exact ⟨m',e.get.mpr ⟨p,_,_,k,.inl ⟨w,rfl⟩⟩⟩
    exact ⟨_,e.get.mpr ⟨p,_,_,k,.inr ⟨w,rfl⟩⟩⟩
  obtain ⟨t,n⟩ := ex.2.1
  refine ⟨_,⟨Framed.unpack.mpr h,_,_,_,_,rfl,mt₀.frm,.inl ⟨_,_,_,fun _ => rfl,g⟩⟩,
    ⟨h,mt₀.single,?_,mt₀.all,mt₀.order,?_,?_⟩,
    ⟨_,e.get.mpr ⟨ex.inside mt₀.frm,_,_,n,.inl ⟨rfl,rfl⟩⟩⟩,?_⟩
  · intro i a p
    exact ⟨(mt₀.ends p).1,(mt₀.ends p).2.1,fr.kept (bound _ _ p)⟩
  · intro i a b p
    exact (fr.leg (bound _ _ p)).symm.trans (mt₀.bottom p)
  · intro i a p
    obtain ⟨_,_,_,z,b,t,v,q⟩ := mt₀.rows p
    have lab := fun y => same i y (mt₀.ends p).1
    refine ⟨_,_,_,z,b,fr.stats (bound _ _ p) t,?_,?_⟩
    · exact v.imp (fun p => ⟨p.1.imp (lab _) (lab _),p.2⟩)
        (fun p => ⟨Or.imp (lab _) (lab _) p.1,p.2⟩)
    intro r y u
    rcases q _ _ u with ⟨i,j,k,c⟩|⟨_,_,_,rfl,w,h₀,c⟩
    · exact .inl ⟨i,j,k,c⟩
    exact .inr ⟨_,_,_,rfl,w,h₀,(fr.leg (bound _ _ p)).mp c⟩
  rintro i v ne ⟨_,t⟩
  exact ⟨_,e.get.mpr ⟨mt₀.frm.data.domain t,_,_,t,.inr ⟨ne,rfl⟩⟩⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.reopen (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (n : StringAt ht₀ M ι₁ K x a e m) (cap : Le e (width ht₀ A M ι₁))
    (one : MarkAt l₁ i m) (same : ∀ j v, j ≠ i → MarkAt l₀ j v → MarkAt l₁ j v)
    (sn : Single (lookup l₁))
    (hold : ∀ {y b g w}, y ≠ x → Receipt ht₀ M ι₀ K y b g w → Le g a →
      Receipt ht₀ M ι₁ K y b g w) :
    Stock ht₀ M ι₁ K D (Refile J x a e) l₁ e := by
  have ae : Le a e := n.elim (fun r => .inr r.2) (fun r => .inl r.bounds.2.1)
  have oe := cap.ord (numeral_ord _ _)
  have oa := ae.ord oe
  have r := bd.mt.frm
  refine ⟨refile_single bd.stock.single,?_,?_,?_⟩
  · rintro y t (⟨rfl,b,rfl⟩|⟨ne,q⟩)
    · rcases n with ⟨_,z⟩|g
      · exact (SetTree.irrefl _ (z ▸ b)).elim
      exact ⟨_,_,_,_,rfl,v,one,g,.inr rfl⟩
    obtain ⟨b,g,j,w,rfl,d,h,t,_⟩ := bd.stock.read q
    have l := bd.last_mark s low p q (Ne.symm ne)
    have u : j ≠ i := fun k => ne (bd.mt.single (k ▸ d) v)
    exact ⟨_,_,_,_,rfl,d,same _ _ u h,hold ne t l,l.chain ae oe⟩
  · intro j y w d h ne
    by_cases b : j = i
    · subst j
      obtain rfl := bd.mt.single d v
      obtain rfl := h.unique sn one
      rcases n with ⟨r,_⟩|g
      · exact (ne r).elim
      exact ⟨_,.inl ⟨rfl,g.bounds.2.1,rfl⟩⟩
    obtain ⟨_,old⟩ := r.mark (bd.mt.ends d).1
    obtain rfl := h.unique sn (same _ _ b old)
    obtain ⟨_,j'⟩ := bd.stock.charge d old ne
    exact ⟨_,.inr ⟨fun e => b (bd.mt.inj (e ▸ d) v),j'⟩⟩
  intro y l t
  rcases SetTree.Build.compare _ _ (member_ord oe t) oa with q|q|q
  · obtain ⟨_,_,_,_,g,_⟩ := bd.stock.ticket p
    rcases bd.stock.cover l ((numeral_ord _ _).1 _ g.within _ q) with k|⟨z,b,g',k,i',t'⟩
    · exact .inl k
    have ne : z ≠ x := by
      intro f
      subst z
      obtain ⟨rfl,_⟩ := pair_split (bd.stock.single k p)
      exact opposite (member_ord oe t) i' q
    exact .inr ⟨_,_,_,.inr ⟨ne,k⟩,i',t'⟩
  · exact .inr ⟨_,_,_,.inl ⟨rfl,q ▸ t,rfl⟩,.inr q.symm,t⟩
  exact .inr ⟨_,_,_,.inl ⟨rfl,oe.1 _ t _ q,rfl⟩,.inl q,t⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.inner (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (ex : Exposed d p₀ l₀ i m)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (l : mem m' m)
    (n : StringAt ht₀ M ι₁ K x a (width ht₀ A M ι₁) m') :
    ∃ l', SingleMove (Diagram d p₀ f l₀) (Diagram d p₀ f l') ∧
      Board (ht₀:=ht₀) M ι₁ K D (Refile J x a (width ht₀ A M ι₁)) d p₀ f l' := by
  obtain ⟨_,_,_,_,q,r⟩ := bd.expose s low p
  have t : Le a u := fr.fin.2 _ q.within
  have o := member_ord (numeral_ord _ _) fr.fin.1
  obtain ⟨_,mv,h,j,k⟩ := bd.mt.stay s ex l fr (fun i y g => t.down o (r i y g))
  exact ⟨_,mv,h,bd.reopen s low p v n (.inr rfl) j k h.frm.data.single
    (fun _ v₀ l => v₀.hold fr (l.chain t o))⟩

theorem Board.peeled (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (ex : Exposed d p₀ l₀ i m) (tip : Register.Later u (width ht₀ A M ι₀))
    (l : mem m' m) (n : StringAt ht₀ M ι₀ K x a u m') :
    ∃ l', Stock ht₀ M ι₀ K D (Refile J x a u) l' u ∧
      MarkAt l' i m' ∧ (∀ j w, j ≠ i → MarkAt l₀ j w → MarkAt l' j w) ∧
      Single (lookup l') := by
  obtain ⟨l',h,k,_⟩ := single_split s bd.mt.frm ex l
  obtain ⟨t,r⟩ := ex.2.1
  have one : MarkAt l' i m' := ⟨_,h.get.mpr ⟨ex.inside bd.mt.frm,_,_,r,.inl ⟨rfl,rfl⟩⟩⟩
  have same : ∀ j w, j ≠ i → MarkAt l₀ j w → MarkAt l' j w := by
    rintro j w ne ⟨_,a⟩
    exact ⟨_,h.get.mpr ⟨bd.mt.frm.data.domain a,_,_,a,.inr ⟨ne,rfl⟩⟩⟩
  exact ⟨_,bd.reopen s low p v n (.inl tip.1) one same k.data.single
    (fun _ v₀ _ => v₀),one,same,k.data.single⟩
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.bottom_batch (low : WRel D) (p : Filed J x' a (width ht₀ A M ι₀))
    (cut : D x x') (ex : Exposed d p₀ l₀ x m)
    (mv : Motion ht₀ M ι₀ ι₁ (zero A) (zero A) x' u' c)
    (l : mem m' m) (n : StringAt ht₀ M ι₀ K x' a u' m')
    (sm : AddressMap x d c b g e h) (lg : AddressMap x' u' c b' g' e' h')
    (mt : Matches ht₀ M ι₁ (Twin D g g') e p₁ W₀ l₁)
    (lab : SiblingData l₀ g x m e l₁) (rep : ∀ k v, Image h k x v → MarkAt l₁ v m') :
    Board (ht₀:=ht₀) M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ (Refile J x' a u') g') e p₁ W₀ l₁ := by
  obtain ⟨_,_,_,_,q,r₀⟩ := bd.expose s low p
  have t : Le a u' := mv.fin.2 _ q.within
  have win : BlockMap D x d x' u' :=
    ⟨low,bd.mt.single,bd.mt.all,fun v _ => t.down lg.ord (r₀ _ _ v),fun v w => bd.mt.order v w,cut⟩
  obtain ⟨L',stk,one,same,sn⟩ := bd.peeled s low p cut ex mv.fin l n
  have trim : Trim D d = D := by
    funext i y
    exact propext ⟨And.right,fun h => ⟨(bd.mt.ends h).1,h⟩⟩
  have sh : Shipment ht₀ M ι₀ ι₁ K D (Refile J x' a u') L' l₁ x d x' u' c
      (zero A) (zero A) b g e h b' g' e' h' := by
    refine ⟨by rw [trim];exact stk,win,mv,.inl rfl,sm,lg,(bd.mt.ends cut).2.1,?_,?_,mt.frm.data.single⟩
    · rintro y j v (⟨rfl,_⟩|⟨_,k⟩) w
      · exact (SetTree.irrefl _ w).elim
      exact bd.safe_cut s low cut ex.2.2.2 k w
    intro i k y j v w
    by_cases eq : i = x
    · subst i
      obtain rfl := w.unique sn one
      exact rep _ _ (sm.origin s v)
    obtain ⟨_,z,old⟩ := bd.mt.frm.mark (sm.coordinates v).2.1
    obtain rfl := w.unique sn (same _ _ eq ⟨_,old⟩)
    exact ⟨_,((lab.at_tile s sm (sm.origin s v) bd.mt.frm.data.single old).resolve_right
      (fun t => eq t.1)).2⟩
  refine ⟨mt,sh.receive s ?_⟩
  intro i w
  by_cases eq : i = x
  · subst i
    exact ⟨_,one⟩
  obtain ⟨_,z⟩ := bd.mt.frm.mark w
  exact ⟨_,same _ _ eq z⟩
end

section
def ResultBoard (M : ℕ) (ι : N) (K : Class₂ A) (z : Obj A) :=
  ∃ D J d p f l, WRel D ∧ WRel J ∧ z = Diagram d p f l ∧ Board (ht₀:=ht₀) M ι K D J d p f l

def Follows (M : ℕ) (ι : N) (K : Class₂ A) (z : Obj A) :=
  ∃ w, SingleMove z w ∧ ResultBoard ht₀ M ι K w

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.hidden_turn (low : WRel D) (tab : WRel J)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (book : Ledger ht₀ M t K) (step : Cheapest ht₀ A M ι₀ ι₁)
    (root : D (zero A) (slot A 3)) (base : GroundBase (ht₀:=ht₀) A M ι₀)
    (tip : Register.Later u (width ht₀ A M ι₀)) (p : HiddenAt J u) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have st := step.1.1
  obtain ⟨x,a,e,k,_,n⟩ := p
  obtain ⟨_,_,_,_,r,h⟩ := bd.stock.ticket k
  have ee : e = width ht₀ A M ι₀ := by
    rcases h with l|l
    · exact (opposite (member_ord (numeral_ord _ _) tip.1) (tip.2 _ l) n).elim
    exact l
  subst e
  obtain ⟨i,m,q,ex,v,bound⟩ := bd.expose s low k
  rcases v.active s book st tip with ⟨_,l,w⟩|⟨mv,_,l,w⟩
  · obtain ⟨_,t',b⟩ := bd.inner s low k q ex (frozen_size ht₀ st tip) l w
    exact ⟨_,t',_,_,_,_,_,_,low,refile_low s tab _ _ _,rfl,b⟩
  have g := member_ord (numeral_ord _ _) tip.1
  have old : ∀ i y, D i y → mem y u :=
    fun _ _ b => Le.down (tip.2 _ v.within) g (bound _ _ b)
  have lock : i = zero A → count ht₀ A M ι₁ = zero A := by
    intro eq
    have eqx := bd.mt.single (eq ▸ q : D (zero A) x) root
    subst x
    exact step.one s book tip mv.paid base
  obtain ⟨_,_,_,_,_,_,step,mt,_,_,_,_,_,sm,lg,lab,rep⟩ :=
    bd.mt.gate s low cl nums q ex l old (lock) mv
  have z := bd.bottom_batch s low k q ex mv l w sm lg mt lab rep
  exact ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,
    sent_low s ht₀ _ _ (refile_low s tab _ _ _) _,rfl,z⟩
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
