import OneYTruth.BareGap.Packed

/-! Three pointed graphs name two old address coordinates and a payload.
Reading a history entry existentially closes its stage and each of the
three representatives. The two ordinal parameters are passed unchanged. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O} {i : Fin (r+1)}

abbrev Vec (Z : Type) := Fin 3 → Z

def encode (n : Vec N) (c : Vec R) (d e : O) : Args 3 N R O :=
  ⟨n,c,fun j => if j = 0 then d else e⟩

def coded (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (x : Vec (Obj A)) (n : Vec N) (c : Vec R) :=
  ∀ j, ∃ p : Point A, Ranking.names B p.graph.rel (c j) ∧ p.root = n j ∧ elem p = x j

theorem exists_code (x : Vec (Obj A)) : ∃ n c, coded B x n c := by
  choose p u using fun j => SetTree.points (x j)
  choose c h using fun j => Ranking.exists_name (B:=B) (p j).graph.rel
  exact ⟨fun j => (p j).root,c,fun j => ⟨_,h j,rfl,u j⟩⟩

def dataAt (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin (r+1)) (d e a : O) (x : Vec (Obj A)) :=
  ∃ n c, coded B x n c ∧ B.rel i (fun _ => a) (encode n c d e)

def hit (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (i : Fin (r+1)) (d e : O) (x : Vec (Obj A)) :=
  ∃ a, dataAt B i d e a x

def eqAt (x y : ℕ) : F 0 (r+1) 3 := equal.rename (Script.Form.args x y)

theorem eqAt_spec {x y : ℕ} {s t : Obj A} (a : regular B v x s) (b : regular B v y t) :
    B.holds v (eqAt x y) ↔ s = t := by
  rw [eqAt,F.rename_spec]
  apply exactEq
  · simpa [regular,represents,Script.Form.args,Val.subst] using a
  simpa [regular,represents,Script.Form.args,Val.subst] using b

def query (i : Fin (r+1)) : F 0 (r+1) 3 :=
  setAt 3 (setAt 4 (setAt 5
    ((eqAt 0 3).both ((eqAt 1 4).both ((eqAt 2 5).both
      (.atom (.call i (keys 0) (encode ![3,4,5] ![3,4,5] 1 2))))))))

theorem query_spec {x : Vec (Obj A)} (m : ∀ j : Fin 3, regular B v j.val (x j)) :
    B.holds v (query i) ↔ dataAt B i (v.ord 1) (v.ord 2) (v.ord 0) x := by
  let w (p q t : Point A) (c f g : R) :=
    bind (bind (bind v 3 p.root c) 4 q.root f) 5 t.root g
  have key (p q t : Point A) (c f g : R) (a : Ranking.names B p.graph.rel c)
      (b : Ranking.names B q.graph.rel f) (d : Ranking.names B t.graph.rel g) :
      B.holds (w p q t c f g)
        ((eqAt 0 3).both ((eqAt 1 4).both ((eqAt 2 5).both
          (.atom (.call i (keys 0) (encode ![3,4,5] ![3,4,5] 1 2)))))) ↔
        x 0 = elem p ∧ x 1 = elem q ∧ x 2 = elem t ∧
          B.rel i (fun _ => v.ord 0) (encode ![p.root,q.root,t.root] ![c,f,g] (v.ord 1) (v.ord 2)) := by
    have h (j : Fin 3) : regular B (w p q t c f g) j.val (x j) := by
      simpa (disch:=omega) only [w,bind,regular,represents,update_of_ne] using m j
    have u : regular B (w p q t c f g) 3 (elem p) := ⟨p,by simp [w,bind,represents,a],rfl⟩
    have l : regular B (w p q t c f g) 4 (elem q) := ⟨q,by simp [w,bind,represents,b],rfl⟩
    have z : regular B (w p q t c f g) 5 (elem t) := ⟨t,by simp [w,bind,represents,d],rfl⟩
    simp only [F.holds_both]
    refine and_congr (eqAt_spec (h 0) u) (and_congr (eqAt_spec (h 1) l)
      (and_congr (eqAt_spec (h 2) z) ?_))
    have k : (w p q t c f g).ord ∘ keys 0 = fun _ => v.ord 0 :=
      funext fun j => by fin_cases j; rfl
    rw [Frame.holds,Frame.atom,k]
    have eq : (w p q t c f g).arg (encode ![3,4,5] ![3,4,5] 1 2) =
        encode ![p.root,q.root,t.root] ![c,f,g] (v.ord 1) (v.ord 2) := by
      simp only [Val.arg,encode,Args.mk.injEq]
      refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> simp [w,bind]
    rw [eq]
  rw [query,setAt_iff A]
  constructor
  · rintro ⟨p,c,a,l⟩
    rw [setAt_iff A] at l
    obtain ⟨q,f,b,l⟩ := l
    rw [setAt_iff A] at l
    obtain ⟨t,g,d,l⟩ := l
    obtain ⟨u,k,z,y⟩ := (key _ _ _ _ _ _ a b d).mp l
    refine ⟨_,_,?_,y⟩
    intro j
    fin_cases j
    · exact ⟨_,a,rfl,u.symm⟩
    · exact ⟨_,b,rfl,k.symm⟩
    exact ⟨_,d,rfl,z.symm⟩
  rintro ⟨n,c,s,k⟩
  obtain ⟨p,a,u,l⟩ := s 0
  obtain ⟨q,b,e,y⟩ := s 1
  obtain ⟨t,d,f,z⟩ := s 2
  refine ⟨p,_,a,(setAt_iff A _ _).mpr ⟨q,_,b,(setAt_iff A _ _).mpr
    ⟨t,_,d,(key _ _ _ _ _ _ a b d).mpr ⟨l.symm,y.symm,z.symm,?_⟩⟩⟩⟩
  have en : ![p.root,q.root,t.root] = n := by funext j; fin_cases j <;> assumption
  have ec : ![c 0,c 1,c 2] = c := by funext j; fin_cases j <;> rfl
  rwa [en,ec]

theorem prior [LinearOrder O] (h : StepModel B S) (i : Fin (r+1)) (d e a b : O)
    (x : Vec (Obj A)) : dataAt (B.mask i (fun _ => a)) i d e b x ↔
      b < a ∧ dataAt B i d e b x := by
  unfold dataAt
  simp only [h.mask_eq]
  exact ⟨fun ⟨n,c,t,k,l⟩ => ⟨k,n,c,t,l⟩,fun ⟨k,n,c,t,l⟩ => ⟨n,c,t,k,l⟩⟩

#print axioms query_spec
end Packed
end OmegaY.PTO.Gap.Aux.Joint
