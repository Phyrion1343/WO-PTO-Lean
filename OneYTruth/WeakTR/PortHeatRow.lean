import OneYTruth.WeakTR.PortHeatOffset

/-! The translated upper interval preserves order and takes successors to successors. Below the pivot the coordinates remain fixed. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


theorem sum_offset (h : mem (zero A) a) (l : Le a i) (o : IsOrd i) :
    ∃ n, IsOrd n ∧ Plus a n i := by
  have oa := l.ord o
  obtain ⟨_,_,_,_,_,_,ht,_,_⟩ := heating s ⟨h,l⟩ o (.inr rfl) oa
  obtain ⟨_,_,m,r⟩ := ht.full l (.inr rfl)
  exact ⟨_,member_ord (ht.index.ordinal ht.order) (ht.scale.bound r).1,index_plus s ht m⟩

theorem sum_compare (oi : IsOrd i) (oj : IsOrd j) (p : Plus a i x) (q : Plus a j y) :
    mem x y ↔ mem i j := by
  refine ⟨?_,sum_lt s oj p q⟩
  intro l
  rcases SetTree.Build.compare _ _ oi oj with r|rfl|r
  · exact r
  · exact (SetTree.irrefl _ (p.unique s oi q ▸ l)).elim
  exact (opposite q.ord (.inl l) (sum_lt s oi q p r)).elim

theorem sum_later (oi : IsOrd i) (oj : IsOrd j) (p : Plus a i x) (q : Plus a j y)
    (l : Register.Later x y) : Register.Later i j := by
  refine ⟨(sum_compare s oi oj p q).mp l.1,?_⟩
  intro z m
  have o := member_ord oj m
  obtain ⟨_,r⟩ := plus s (p.le.ord p.ord) o
  rcases l.2 _ (sum_lt s oj r q m) with t|rfl
  · exact .inl ((sum_compare s o oi r p).mp t)
  exact .inr (sum_index s o oi r p)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ShiftRow.ord (p : ShiftRow c k i j) (o : IsOrd i) : IsOrd j := by
  rcases p with ⟨_,rfl⟩|⟨_,_,_,_,_,t⟩
  · exact o
  exact t.ord

theorem ShiftRow.at_zero_copy (p : ShiftRow c (zero A) i j) : i = j := by
  rcases p with ⟨_,rfl⟩|⟨_,_,r,o,a,t⟩
  · rfl
  obtain rfl := r.zero_right
  exact a.unique s o t

theorem ShiftRow.total (oc : IsOrd c) (o : IsOrd k) (pos : mem (zero A) c) (oi : IsOrd i) :
    ∃ j, ShiftRow c k i j := by
  rcases SetTree.Build.compare _ _ oi oc with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  obtain ⟨_,r⟩ := plus s oc o
  obtain ⟨_,ord₀,q⟩ := sum_offset s pos (h.symm.imp id Eq.symm) oi
  obtain ⟨_,t⟩ := plus s r.ord ord₀
  exact ⟨_,.inr ⟨_,_,r,ord₀,q,t⟩⟩

theorem ShiftRow.lt (o : IsOrd k) (p : ShiftRow c k i v) (q : ShiftRow c k j w) :
    mem v w ↔ mem i j := by
  rcases p with ⟨l,rfl⟩|⟨a,n,pa,ord₀,pi,pv⟩ <;> rcases q with ⟨h,rfl⟩|⟨b,m,pb,om,pj,pw⟩
  · rfl
  · exact iff_of_true (pw.le.down pw.ord (pb.le.down pb.ord l)) (pj.le.down pj.ord l)
  · have oc := pa.le.ord pa.ord
    exact iff_of_false (fun p => SetTree.irrefl _ ((pa.le.chain pv.le pv.ord).up oc (oc.1 _ h _ p)))
      (fun p => SetTree.irrefl _ (pi.le.up oc (oc.1 _ h _ p)))
  obtain rfl := pa.unique s o pb
  exact (sum_compare s ord₀ om pv pw).trans (sum_compare s ord₀ om pi pj).symm

theorem ShiftRow.next (o : IsOrd k) (p : ShiftRow c k i v) (q : ShiftRow c k j w)
    (l : Register.Later i j) (h : mem c j) (oc : IsOrd c) : Register.Later v w := by
  rcases p with ⟨m,rfl⟩|⟨a,n,pa,ord₀,pi,pv⟩
  · exact (opposite (member_ord oc m) (l.2 _ h) m).elim
  rcases q with ⟨m,rfl⟩|⟨b,t,pb,ot,pj,pw⟩
  · exact (SetTree.irrefl _ (pi.le.up (pa.le.ord pa.ord) ((pa.le.ord pa.ord).1 _ m _ l.1))).elim
  obtain rfl := pa.unique s o pb
  exact pv.next s pw (sum_later s ord₀ ot pi pj l) ot

#print axioms ShiftRow.next

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
