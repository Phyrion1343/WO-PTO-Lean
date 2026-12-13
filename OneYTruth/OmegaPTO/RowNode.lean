import OneYTruth.OmegaPTO.RowRoots
import OmegaY.Expansion.PreservedEventDepth

/-! The right copy preserves the exponent of each immediate upper,
including the potentially subdivided edge at the root column. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

theorem selector_below {A : Mountain} {u : (Frame.ofMountain A).Node} {γ : Row}
    (r : Real u) (l : (Frame.ofMountain A).height u < γ)
    (run : below A u.1.val γ = .ok (ref u)) : Below (Frame.ofMountain A) γ u := by
  refine ⟨r,l,?_⟩
  intro v uv
  by_contra! lt
  obtain ⟨c,i⟩ := upper_spec uv
  obtain ⟨nodes,hc,hv⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node A v)
  have col : A[u.1.val]? = some nodes := by rw [← c]; exact hc
  have le : v.2.val ≤ u.2.val := below_max_index col run hv lt
  omega

namespace OneBlock
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain} {w : OneBlock p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

def RootPaths (_ : OneBlock p B) : Prop :=
  ∀ {α} {x y : Fin (F).width}, y.val = p.root.column → Path F α x y →
    ∃ i j : Fin (G).width, i.val = x.val ∧ j.val = front.length ∧ Path G α i j

theorem Maps.terminal (s : w.Maps u z) (ru : Real u) (h : (F).upper u = none) :
    (G).upper z = none := by
  have rz := s.real ru
  cases s with
  | fixed _ e =>
    rw [Executable.ref_injective _ (e.trans (w.preserved.mapNode_ref u).symm)]
    exact w.preserved.mapNode_upper_none h
  | copied l a e => exact (Maps.copied l a e).top ru l h
  | base a e =>
    have n := build_normal_of_success p.reduced_build
    have no : (F).P u = none := by
      cases hp : (F).P u with
      | none => rfl
      | some v =>
        obtain ⟨t,ht⟩ := n.upper_of_parent hp
        rw [h] at ht
        contradiction
    have eq : (G).P z = ((F).P u).map w.preserved.mapNode := by
      rcases lt_trichotomy u.2.val p.root.index with low | same | high
      · obtain ⟨t,ht⟩ := p.root_upper_of_before_badRoot a.source_column low
        rw [h] at ht
        contradiction
      · exact w.root_at a e same
      · exact w.root_high a e ru high
    rw [no,Option.map_none] at eq
    cases f : (G).upper z with
    | none => rfl
    | some t =>
      obtain ⟨q,hq,_⟩ := w.normal.upper_step z t rz f
      rw [eq] at hq
      contradiction

theorem root_bump (a : w.Root u) (e : ref z = a.reference) (hp : (F).P u = some v) :
    Row.bump ((G).height z) (Row.jump ((F).height u) ((F).height v)) = (F).aboveHeight u := by
  have n := build_normal_of_success p.reduced_build
  obtain ⟨t,ht⟩ := n.upper_of_parent hp
  have lt := w.state.root_endpoint_below_upper w.pos a hp ht
  rw [← aboveHeight_of_upper ht,n.above_row hp,Row.B] at lt
  rw [n.above_row hp,Row.B,show (G).height z = a.target.row from
    congrArg Cell.row (root_cell a e)]
  exact (Row.bump_eq_of_jump_le (Row.jump_le_of_lt_bump a.target_lower lt)).symm

theorem root_upper (rp : w.RootPaths) (a : w.Root u) (e : ref z = a.reference)
    (hp : (F).P u = some v) :
    ∃ t, (G).upper z = some t ∧ (G).height t = (F).aboveHeight u := by
  have n := build_normal_of_success p.reduced_build
  have ru := (parent_below n hp rfl).1.real
  have rz := (Maps.base a e).real ru
  rcases lt_or_ge u.2.val p.root.index with low|high
  · obtain ⟨t,ht⟩ := n.upper_of_parent hp
    have cz : z.1.val = p.reduced.size - 1 := (congrArg Ref.column e).trans a.reference_column
    have run : below B z.1.val ((F).height t) = .ok (ref z) := by
      rw [cz,e,w.preserved.below (by rw [red_size p]; omega)]
      exact w.state.low_root_endpoint_below w.pos a ru low ht
    have lt : (G).height z < (F).height t := by
      rw [show (G).height z = a.target.row from congrArg Cell.row (root_cell a e)]
      exact w.state.root_endpoint_below_upper w.pos a hp ht
    have bz := selector_below rz lt run
    have path : Path F ((F).height t) v.1 u.1 := .one ⟨u,v,rfl,rfl,hp,aboveHeight_of_upper ht⟩
    obtain ⟨_,_,_,cj,s⟩ := rp a.source_column path
    obtain ⟨q,y,_,cy,seg⟩ := s.segment w.normal
    rw [red_size p,Nat.add_sub_cancel] at cz
    have id := bz.unique seg.child w.normal.toOrdered (cy.trans (Fin.ext (cj.trans cz.symm)))
    subst y
    obtain ⟨b,hb⟩ := w.normal.upper_exists z rz
      (lt_of_le_of_lt (w.normal.real_positive q seg.parent.real) seg.smaller)
    exact ⟨_,hb,(aboveHeight_of_upper hb).symm.trans
      (seg.upper.trans (aboveHeight_of_upper ht).symm)⟩
  · have eq : (G).P z = ((F).P u).map w.preserved.mapNode := by
      rcases high.eq_or_lt with same|gt
      · exact w.root_at a e same.symm
      · exact w.root_high a e ru gt
    rw [hp,Option.map_some] at eq
    obtain ⟨t,ht⟩ := w.normal.upper_of_parent eq
    refine ⟨_,ht,?_⟩
    rw [← aboveHeight_of_upper ht,w.normal.above_row eq,Row.B,w.preserved.mapNode_height,
      ← root_bump a e hp,show (G).height z = a.target.row from congrArg Cell.row (root_cell a e),
      w.state.root_endpoint_parent_jump w.pos a hp]

theorem Maps.above (s : w.Maps u z) (rp : w.RootPaths) (hp : (F).P u = some v) :
    ∃ t, (G).upper z = some t ∧
      (G).height t = Row.bump ((G).height z) (Row.jump ((F).height u) ((F).height v)) := by
  have n := build_normal_of_success p.reduced_build
  rcases lt_or_ge p.root.column u.1.val with right|left
  · obtain ⟨r,_,f,j⟩ := s.edge right hp
    obtain ⟨t,ht⟩ := w.normal.upper_of_parent f
    refine ⟨_,ht,?_⟩
    rw [← aboveHeight_of_upper ht,w.normal.above_row f,Row.B,j]
  · cases s with
    | fixed _ e =>
      obtain ⟨t,ht⟩ := n.upper_of_parent hp
      rw [Executable.ref_injective _ (e.trans (w.preserved.mapNode_ref u).symm)]
      refine ⟨_,w.preserved.mapNode_upper ht,?_⟩
      rw [w.preserved.mapNode_height,w.preserved.mapNode_height,← aboveHeight_of_upper ht,
        n.above_row hp,Row.B]
    | base a e => rw [root_bump a e hp]; exact root_upper rp a e hp
    | copied l _ _ => exact (not_lt_of_ge left l).elim

theorem Maps.below (s : w.Maps u z) (rp : w.RootPaths) {d : Nat}
    (b : Below F (Row.bump ((F).height u) d) u) :
    Below G (Row.bump ((G).height z) d) z := by
  refine ⟨s.real b.real, Row.lt_bump _ _,?_⟩
  intro t ht
  cases f : (F).upper u with
  | none => rw [s.terminal b.real f] at ht; contradiction
  | some q =>
    obtain ⟨v,hp,row,_⟩ := (build_normal_of_success p.reduced_build).upper_step _ _ b.real f
    obtain ⟨r,hr,eq⟩ := s.above rp hp
    have le := b.barrier q f
    rw [row,Row.B] at le
    rw [Option.some.inj (ht.symm.trans hr),eq]
    exact Row.bump_mono_exponent _ ((Row.bump_strictMono_exponent _).le_iff_le.mp le)

end OneBlock
end OmegaY.PTO
#print axioms OmegaY.PTO.OneBlock.Maps.below

