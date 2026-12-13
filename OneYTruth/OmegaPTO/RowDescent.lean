import OneYTruth.OmegaPTO.RowBasic

/-!
# Descent to every ready lower row

The proof traverses a successful numerical search backwards. If a
candidate lies below the requested cut but is rejected, its own parent
is found before the successful endpoint (possibly at that endpoint).
This forces the next row of the candidate to lie at or below the cut,
contrary to maximality of the executable Q lookup. Thus we need no
assumption about absent rows in intermediate columns.
-/
namespace OmegaY.PTO
open Geometry Geometry.Frame

variable {F : Frame} {α β : Row} {x y : Fin F.width} {u p q : F.Node}

/-- A ready cut strictly below the upper row of an actual leg cannot
exceed its lower endpoint in the source column. -/
theorem ready_le (n : F.Normal) (hp : F.P u = some p)
    (ha : Ready F α p.1) (lt : α < F.aboveHeight u) : α ≤ F.height u := by
  by_contra! h
  have l := P_height_le n.toOrdered hp
  have pb : Below F α p :=
    ⟨(parent_below n hp rfl).2.real,l.trans_lt h,fun v hv =>
      lt.le.trans ((parent_below n hp rfl).2.barrier v hv)⟩
  obtain ⟨w,c,b,t,d⟩ := ha
  have e := pb.unique b n.toOrdered c
  subst w
  subst α
  rw [n.above_row hp,Row.B,Row.bump_eq_of_jump_le (a := F.height u) (b := F.height p)
    le_rfl] at lt
  have j := (Row.bump_strictMono_exponent _).lt_iff_lt.mp lt
  have p_lt : F.height p < F.height u := lt_of_le_of_ne l (by
    intro e
    rw [e, Row.jump_self] at j
    omega)
  rw [Row.jump_comm] at j
  exact not_le_of_gt h ((Row.bump_mono_exponent _ (by omega :
    t ≤ Row.jump (F.height p) (F.height u) - 1)).trans (Row.bump_last_le p_lt))

private theorem no_early_drop (n : F.Normal) (hp : F.P u = some p)
    (ha : Ready F α p.1) (lt : α < F.aboveHeight u)
    {a r : F.Node} (aq : F.Q a = some q) (la : α ≤ F.height a)
    (qq : F.P q = some r) (pr : F.height p ≤ F.height r) : α ≤ F.height q := by
  by_contra! h
  have lp := pr.trans (P_height_le n.toOrdered qq)
  have pb : Below F α p :=
    ⟨(parent_below n hp rfl).2.real,lp.trans_lt h,fun v hv =>
      lt.le.trans ((parent_below n hp rfl).2.barrier v hv)⟩
  obtain ⟨w,c,bw,t,d⟩ := ha
  have e := pb.unique bw n.toOrdered c
  subst w
  subst α
  have j := Row.jump_le_of_lt_bump lp h
  have jr : Row.jump (F.height q) (F.height r) ≤ t := by
    rw [Row.jump_comm]
    exact (Row.jump_le_between pr (P_height_le n.toOrdered qq) j).2
  obtain ⟨v,qv⟩ := n.upper_of_parent qq
  have hv := la.trans_lt (Q_upper_gt n.toOrdered aq qv)
  rw [← aboveHeight_of_upper qv,n.above_row qq,Row.B] at hv
  exact not_le_of_gt hv ((Row.bump_mono_exponent _ jr).trans
    (Row.bump_eq_of_jump_le j).symm.le)

/-- Every Q step taken high enough is a numerical leg at its starting
height. The leg starts one index lower in that same column. -/
private theorem q_leg (n : F.Normal) (ha : Ready F α x)
    (hq : F.Q u = some q) (l : α ≤ F.height u) :
    ∃ v r : F.Node, F.P v = some r ∧ F.aboveHeight v = F.height u ∧
      v.1 = u.1 ∧ v.2.val < u.2.val ∧ r.1 = q.1 := by
  obtain ⟨w,_,b,_⟩ := ha
  obtain ⟨v,hv,vw,vc,vi⟩ := real_lower_of_height_lt n.toOrdered b.real (b.lt.trans_le l)
  obtain ⟨r,vr,_,_,left⟩ := n.upper_step v u hv vw
  obtain ⟨s,hs,_,_,cs,_⟩ := Q_spec n.toOrdered hq
  have e : r = s := by
    have er := Option.some.inj (left.symm.trans hs)
    have el : F.lookup (ref r) = F.lookup (ref s) := congrArg F.lookup er
    simpa only [lookup_ref, Option.some.injEq] using el
  subst s
  exact ⟨v,r,vr,aboveHeight_of_upper vw,vc,vi,cs.symm⟩

private theorem pull (n : F.Normal) (hp : F.P u = some p)
    (ha : Ready F α p.1) (lt : α < F.aboveHeight u)
    (ih : ∀ v r : F.Node, (v.1.val < u.1.val ∨ v.1 = u.1 ∧ v.2.val < u.2.val) →
      F.P v = some r → Ready F α r.1 → α < F.aboveHeight v → Path F α r.1 v.1)
    {a : F.Node} (first : F.Q a = some q) (trace : Hit F (F.value u) q p)
    (la : α ≤ F.height a) (ca : a.1.val < u.1.val ∨ a = u) : Path F α p.1 a.1 := by
  have hop (j k : F.Node) (jk : F.Q j = some k) (lj : α ≤ F.height j)
      (cj : j.1.val < u.1.val ∨ j = u) (rk : Ready F α k.1) : Path F α k.1 j.1 := by
    obtain ⟨v,r,vr,eq,vc,vi,rc⟩ := q_leg n ha jk lj
    rw [← vc,← rc]
    rcases lt_or_eq_of_le lj with h | h
    · refine ih v r ?_ vr (rc.symm ▸ rk) (h.trans_eq eq.symm)
      rcases cj with c | rfl
      · exact .inl (by rw [vc]; exact c)
      · exact .inr ⟨vc,vi⟩
    · exact .one ⟨v,r,rfl,rfl,vr,eq.trans h.symm⟩
  induction trace generalizing a with
  | here _ _ => exact hop _ _ first la ca ha
  | @next q z p reject qz tail rec =>
    have col : q.1.val < u.1.val :=
      lt_of_lt_of_le (Q_column_lt n.toOrdered first) (ca.elim (fun h => h.le)
        (fun e => by rw [e]))
    have rq := (q_leg n ha first la).choose_spec
    have real : Real a := by
      obtain ⟨_,_,_,_,h,_⟩ := rq
      exact Nat.zero_lt_of_lt h
    have qpos := n.real_positive q (Q_real n.toOrdered real first)
    have le : F.value u ≤ F.value q := le_of_not_gt fun h => reject ⟨qpos,h⟩
    obtain ⟨r,wide,endq⟩ := tail.loosen le
    have qr := (P_iff n.toOrdered).mpr ⟨z,qz,wide⟩
    have lq := no_early_drop n hp ha lt first la qr (endq.height_le n.toOrdered)
    have back := rec hp ha qz lq (.inl col)
    exact back.trans (hop _ _ first la ca (back.ready n).2)

theorem edge_descent (n : F.Normal) (hp : F.P u = some p)
    (ha : Ready F α p.1) (lt : α < F.aboveHeight u) : Path F α p.1 u.1 := by
  generalize hc : u.1.val = c
  induction c using Nat.strongRecOn generalizing u p with
  | ind c outer =>
    generalize hi : u.2.val = i
    induction i using Nat.strongRecOn generalizing u p with
    | ind i inner =>
      obtain ⟨q,hq,tr⟩ := (P_iff n.toOrdered).mp hp
      refine pull n hp ha lt ?_ hq tr (ready_le n hp ha lt) (.inr rfl)
      intro v r h vr ar av
      rcases h with left | ⟨eq,low⟩
      · exact outer v.1.val (left.trans_eq hc) vr ar av rfl
      · exact inner v.2.val (low.trans_eq hi) vr ar av (by rw [eq,hc]) rfl

theorem Leg.descend (e : Leg F β x y) (n : F.Normal)
    (ha : Ready F α x) (lt : α < β) : Path F α x y := by
  obtain ⟨u,p,rfl,rfl,hp,rfl⟩ := e
  exact edge_descent n hp ha lt

theorem Path.descend (s : Path F β x y) (n : F.Normal)
    (ha : Ready F α x) (lt : α < β) : Path F α x y := by
  induction s with
  | one e => exact e.descend n ha lt
  | step _ e ih => exact ih.trans (e.descend n (ih.ready n).2 lt)

theorem descent_build {values : List Nat} {mountain : Canonical.Mountain}
    (build : Canonical.build values = .ok mountain)
    {a b : Fin (Frame.ofMountain mountain).width}
    (s : Path (Frame.ofMountain mountain) β a b)
    (ha : Ready (Frame.ofMountain mountain) α a) (lt : α < β) :
    Path (Frame.ofMountain mountain) α a b :=
  s.descend (Canonical.build_normal_of_success build) ha lt

end OmegaY.PTO

#print axioms OmegaY.PTO.descent_build

