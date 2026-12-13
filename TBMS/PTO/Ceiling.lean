import TBMS.PTO.Freeze
import TBMS.PTO.FairEmbed

namespace TBMS.PTO.Interval
open OneY.PairPTO Ordinal
open scoped Ordinal
noncomputable section

abbrev C := Source.Point 1
abbrev R : C → C → Prop := Source.lt
def cap := typein R (Source.left 1)

theorem cap_fixed : ω ^ cap = cap :=
  (Source.pair 1).fixed ((Source.pair 1).initial 0 (by decide))

theorem omega_lt : ω < cap := by
  have h₀ : 0 < cap := (opow_pos _ omega0_pos).trans_eq cap_fixed
  have h₁ : 1 < cap := (one_lt_opow.mpr ⟨one_lt_omega0,h₀.ne'⟩).trans_eq cap_fixed
  exact (opow_one ω).symm.trans_lt
    (((isNormal_opow one_lt_omega0).strictMono h₁).trans_eq cap_fixed)

theorem cap_lt : cap < type OneY.Numeric.GeneratedLt :=
  (typein_lt_type R _).trans ((fullType_bounds 1).2.trans (rho_lt_alpha _))

theorem below (L : Nat → Nat → Prop) [w : IsWellOrder Nat L] (l : type L < cap) :
    ∃ wo : IsWellOrder Nat (Fair.Lt L), @Ordinal.type _ _ wo < cap := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT C := ⟨(sourceOrder 1).wf⟩
  let P : Pair 1 ((· < ·) : C → C → Prop) := Source.pair 1
  have lt : type L < typein R P.left := l
  obtain ⟨t,ht⟩ := typein_surj R (lt.trans (typein_lt_type _ _))
  have tp : t < P.left := (typein_lt_typein R).mp (ht.trans_lt lt)
  obtain ⟨x,y,z,tx,xy,yz,zp,rel⟩ := room P tp
  have names (i : Nat) := typein_surj R ((typein_lt_type L i).trans
    (lt.trans (typein_lt_type _ _)))
  choose h eh using names
  have inc : ∀ ⦃i j⦄, L i j → h i < h j := by
    intro i j e
    apply (typein_lt_typein R).mp
    rw [eh,eh]
    exact (typein_lt_typein L).mpr e
  have gap (i) : h i < t := (typein_lt_typein R).mp (by rw [eh,ht]; exact typein_lt_type _ _)
  let W := freeze P h (fun {_ _ _ _} a b => source_trans a b) inc gap tx xy rel
  letI wo := Fair.ordered W
  obtain ⟨d⟩ := Fair.embed W
  let emb : Fair.Lt L ↪r Subrel R (fun i => R i z) :=
    ⟨⟨fun j => ⟨(d j).val,(d j).property.2.trans_lt yz⟩,
      fun _ _ e => d.injective (Subtype.ext (congrArg (fun a : {j : C // R j z} => a.val) e))⟩,d.map_rel_iff⟩
  refine ⟨wo,emb.ordinal_type_le.trans_lt ?_⟩
  rw [type_subrel]
  exact (typein_lt_typein R).mpr zp

end
end TBMS.PTO.Interval
#print axioms TBMS.PTO.Interval.below
