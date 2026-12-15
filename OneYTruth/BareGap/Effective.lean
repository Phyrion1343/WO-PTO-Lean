import OneYTruth.BareGap.Trace

/-! Numerical observations are representable in the countable arithmetic vocabulary. Only mark and residual work require an existential search. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Standard
open Scripts Encodable
open scoped Classical

theorem project {T : Type} [Denumerable T]
    {p : ℕ × ℕ → T → Prop}
    (h : PrimrecPred (fun z : (ℕ × ℕ) × T => p z.1 z.2)) :
    REPred (fun z => ∃ t, p z t) := by
  let test := fun z : ℕ × ℕ => fun i => p z (Denumerable.ofNat T i)
  have q : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => test z.1 z.2) :=
    h.comp (Primrec.fst.pair ((Primrec.ofNat T).comp Primrec.snd))
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (test z i))) :=
    Partrec.rfind q.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro b
    obtain ⟨i,u,_⟩ := Nat.rfind_dom.mp b
    exact ⟨_,of_decide_eq_true (show decide (test z i) = true from
      (Part.mem_some_iff.mp u).symm)⟩
  rintro ⟨t,a⟩
  have eq : Denumerable.ofNat T (encode t) = t := encode_injective (Denumerable.encode_ofNat _)
  have b : test z (encode t) := by unfold test; rwa [eq]
  exact Nat.rfind_dom.mpr ⟨_,Part.mem_some_iff.mpr (decide_eq_true b).symm,fun _ => trivial⟩

theorem width_pr (d m : ℕ) : Primrec (board d m).width := Primrec.fst.comp (Primrec.ofNat Box)

def marked (d m : ℕ) (x _ : ℕ) := mark d m x

theorem mark_re (d m : ℕ) :
    REPred (fun z : ℕ × ℕ => marked d m z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun w : List ℕ × List Cmd =>
    trace d m w.1 w.2 = some (unpack z.1)
  have h : PrimrecPred (fun z : (ℕ × ℕ) × List ℕ × List Cmd => p z.1 z.2) := by
    let s := d+1
    have b := primrec_evalB (α := (ℕ × ℕ) × List ℕ × List Cmd) (Primrec.const s)
      (Primrec.fst.comp Primrec.snd) (Primrec.const (some (Codes.initial s m)))
    exact Primrec.eq.comp (primrec_runB (Primrec.const s) (Primrec.snd.comp Primrec.snd) b)
      (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp Primrec.fst)))
  exact (project (p := p) h).of_eq fun _ =>
    ⟨fun ⟨w,h⟩ => ⟨w.1,w.2,h⟩,fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩

def tasks (d : ℕ) (x y : ℕ) := work d x y.unpair.1 y.unpair.2

theorem work_re (d : ℕ) :
    REPred (fun z : ℕ × ℕ => tasks d z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun w : List Cmd × ℕ =>
    w.1.length = z.2.unpair.2 ∧
    cutB (d+1) w.2 (runB (d+1) w.1 (some (unpack z.1))) = some (unpack z.2.unpair.1)
  have h : PrimrecPred (fun z : (ℕ × ℕ) × List Cmd × ℕ => p z.1 z.2) := by
    have u := Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := List Cmd × ℕ)))
    have f := Primrec.fst.comp (Primrec.snd (α := ℕ × ℕ) (β := List Cmd × ℕ))
    have g := primrec_runB (Primrec.const (d+1)) f
      (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.eq.comp (Primrec.list_length.comp f) (Primrec.snd.comp u)).and
      (Primrec.eq.comp (primrec_cutB (Primrec.const (d+1)) (Primrec.snd.comp Primrec.snd) g)
        (Primrec.option_some.comp ((Primrec.ofNat Box).comp (Primrec.fst.comp u))))
  exact (project (p := p) h).of_eq fun _ =>
    ⟨fun ⟨w,h⟩ => ⟨w.1,w.2,h⟩,fun ⟨a,b,h⟩ => ⟨(a,b),h⟩⟩

def fact {d m : ℕ} (i : Fin (d+m)) (z w : ℕ) :=
  (board d m).edge z i w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2

theorem edge_pr (d m : ℕ) (i : Fin (d+m)) : PrimrecRel (fact (d := d) (m := m) i) := by
  have b := (Primrec.ofNat Box).comp (Primrec.fst (α := ℕ) (β := ℕ))
  have t := Primrec.unpair.comp (Primrec.snd (α := ℕ) (β := ℕ))
  have u := Primrec.unpair.comp (Primrec.snd.comp t)
  have a := Primrec.fst.comp t
  have x := Primrec.fst.comp u
  have y := Primrec.snd.comp u
  have price := primrec_read b (Primrec.const (min i.val d)) a a
  have index : Primrec (fun z : ℕ × ℕ => band d m (min i.val d)
      ((Scripts.read (unpack z.1)).2 (min i.val d) z.2.unpair.1 z.2.unpair.1)) := by
    unfold band
    split
    · exact Primrec.const _
    exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_sub.comp price (Primrec.const 1))
  exact (Primrec.nat_le.comp a x).and ((Primrec.nat_lt.comp x y).and
    ((Primrec.nat_lt.comp y (Primrec.fst.comp b)).and
    ((Primrec.eq.comp (primrec_read b (Primrec.const (min i.val d)) a x) price).and
    ((Primrec.nat_lt.comp (Primrec.const 0) price).and
    ((Primrec.nat_le.comp price (primrec_read b (Primrec.const (min i.val d)) x y)).and
    (Primrec.eq.comp index (Primrec.const i.val)))))))

#print axioms work_re
#print axioms mark_re
#print axioms edge_pr
end Standard

end OneY.PairPTO.ACA.Geo.Mixed
