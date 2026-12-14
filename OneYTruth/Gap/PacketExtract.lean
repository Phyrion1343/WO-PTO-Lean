import OneYTruth.Gap.PacketClock

/-! Extract the family of actual levels and the start graph at every
internal natural index. Neither is postulated in the model interface. -/
namespace OmegaY.PTO.Gap.Thin.PacketTower
open Reduct
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c d x y z s l i j f g t : U} {H : HeadData V} {k : ℕ} {N : Num V}

theorem at_height {L : U → U} (H : HeadData V) (D : Family V c g z L)
    (head : L H.height = H.carrier) (mi : Levels.Through V c i) (hi : Mem V H.height i) :
    Mem V H.height (L i) := by
  obtain ⟨j,hj,b⟩ := succ H (mi.ord D.run.1) hi
  have tr := D.trans H _ (.inl (mi.down D.run.1 hi))
  have st := (D.step H (mi.trans D.run.1 hj) b tr).1
  rw [head] at st
  have ma := st.level H ((H.old _).mp H.shared)
  obtain ⟨v,m,e⟩ := HeadClock.trace_exists st ma
  have eq := Canonical.ext H v H.height fun x => by rw [e,H.ordinals,← H.old]
  rw [eq] at m
  rcases hj with j|rfl
  · exact D.nested H _ _ j mi _ m
  · exact m

theorem extract {w u v : U} (H : HeadData V)
    (layout : Check.Layout V k N.val H.height d f H.omega b c s u t)
    (run : Levels.History.Runs V c g z)
    (head : Levels.Row V g H.height H.carrier v w) :
    ∃ D : Data H k N, D.c = c ∧ D.g = g ∧ D.last = z ∧ D.d = d ∧
      ∀ i, Mem V i d → Below V i (D.start i) := by
  classical
  obtain ⟨grid,_,_,_,sum,⟨graph,_⟩,ticks⟩ := layout
  obtain ⟨L,F⟩ := family H run
  have eq := (F.unique head).symm
  let start := fun i => if h : Mem V i d then (graph.2 i h).choose else H.height
  have rd (i : U) (h : Mem V i d) (x : U) : Graph.Entry V u i x ↔ start i = x := by
    simp only [start,dif_pos h]
    obtain ⟨m,n⟩ := (graph.2 i h).choose_spec
    exact ⟨fun q => (n _ q).symm,fun e => e ▸ m⟩
  have stage (i : U) (h : Mem V i d) : Stage H s i (start i) ∧ Mem V (start i) c := by
    obtain ⟨l,x,y,m,_,p,q,_,b,_⟩ := ticks i h
    have e := (rd _ h _).mp m
    rw [e]
    exact ⟨⟨l,p,q⟩,b⟩
  have above (i : U) (h : Mem V i d) := (stage i h).1.above H sum
  let D : Data H k N := {
    d := d, f := f, c := c, g := g, last := z, L := L, start := start,
    startGraph := u, startEntry := rd, grid := grid, run := run, rows := F.rows,
    head := eq, trans := F.trans H, nested := F.nested H
    stage := fun i m => ⟨(above i m).1,(stage i m).2⟩
    inc := fun i j l m => Stage.increase H (stage i (grid.2.2.1.1 _ m _ l)).1 (stage j m).1 l
    lim := fun i m => Stage.limit H sum (stage i m).1
    height := fun i m => at_height H F eq (.inl (stage i m).2) (above i m).1 }
  exact ⟨D,rfl,rfl,rfl,rfl,fun i m => (above i m).2⟩

theorem all {ex : Bool} (M : Universe Truth.checks k ex V) (N : Num V) :
    ∃ D : Data M.toHeadData k N, ∀ i, Mem V i D.d → Below V i (D.start i) := by
  obtain ⟨d,f,b,c,s,u,t,g,z,l,r,_,_,m⟩ := M.read N
  rw [Truth.local_exact] at r
  obtain ⟨D,_,_,_,rfl,h⟩ := extract M.toHeadData (N:=N) l r m
  exact ⟨D,h⟩

theorem covered (M : Universe Truth.checks k true V) (x : U) :
    ∃ (N : Num V) (D : Data M.toHeadData k N) (b : U),
      Check.Cut V k N.val M.height b D.c ∧ Mem V x D.last := by
  obtain ⟨N,d,f,b,c,s,u,t,l,g,z,r,⟨a,A,v,w,ha,hA,m⟩,h⟩ := M.cover rfl x
  rw [(M.nameHeight _).mp ha,(M.nameA _).mp hA] at m
  rw [Truth.local_exact] at r
  obtain ⟨D,p,_,q,_,_⟩ := extract M.toHeadData (N:=N) l r m
  exact ⟨N,D,b,p.symm ▸ l.2.2.1,q.symm ▸ h rfl⟩

#print axioms all
#print axioms covered
end OmegaY.PTO.Gap.Thin.PacketTower
