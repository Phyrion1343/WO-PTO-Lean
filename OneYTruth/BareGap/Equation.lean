import OneYTruth.BareGap.Program

/-! The unmasked equation on objects. Existential quantification over representatives does not change the answer. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

abbrev Request (Z : Type) := Lex (Keys 1 Z) → Z → Prop

def flat (A : SetTree.Arithmetic B.test B.sets) (q : Script.Form 1)
    (s : Lex (Keys 1 (Obj A))) (z : Obj A) :=
  q.eval SetTree.mem id (fun _ _ => False) (fun _ => z) (Script.addr (ofLex s))

theorem flat_spec (q : Script.Form 1) (d e : O) (t : Keys 1 (Obj A)) :
    Probe B (applyTo F.bot q) d e t (flat A q) := by
  intro w x l m _ _ s
  exact apply_spec (J:=fun _ _ => False) (fun _ _ _ _ _ _ _ => Iff.rfl) q l m s

variable [LinearOrder O] {c : Codes r}

def evalAt (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (c : Codes r) (i : Fin (r+1)) (d e a : O) (x : Vec (Obj A)) :=
  (∃ b, b < a ∧ Reach.fits (B:=B) d (x 1) b) ∧
  flat A (c.active i) (toLex ![x 0,x 1]) (x 2) ∧
  c.step.eval SetTree.mem id
    (history (B.mask i (fun _ => a)) i d e ![x 0,x 1] (flat A c.early))
    (fun _ => x 2) (Script.addr ![x 0,x 1])

theorem work_spec (g : StepModel B (program c))
    (i : Fin (r+1)) {d e a : O} {x : Vec (Obj A)} (l : v.ord 0 = a)
    (f : v.ord 1 = d) (k : v.ord 2 = e) (s : ∀ j : Fin 3, regular B v j.val (x j)) :
    (B.mask i (fun _ => a)).holds v (work c i) ↔ evalAt B c i d e a x := by
  subst d e
  let C := B.mask i (fun _ => a)
  have t : ∀ j : Fin 3, regular C v j.val (x j) := s
  rw [work,F.holds_both,F.holds_both,gate_spec g (paired c) i a l (s 1)]
  exact and_congr Iff.rfl (and_congr
    (apply_spec (B:=C) (J:=fun _ _ => False) (fun _ _ _ _ _ _ _ => Iff.rfl) _ rfl rfl t)
    (apply_spec (B:=C) (fetch_spec (B:=C) (i:=i) (flat_spec (B:=C) c.early _ _ ![x 0,x 1])) _ rfl rfl t))

theorem rule (g : StepModel B (program c)) (i : Fin (r+1)) {d e : O} (ne : d ≠ e)
    (a : O) (x : Vec (Obj A)) :
    dataAt B i d e a x ↔ evalAt B c i d e a x := by
  have eq (n : Vec N) (m : Vec R) (s : coded B x n m) :
      B.rel i (fun _ => a) (encode n m d e) ↔ evalAt B c i d e a x := by
    rw [data_rule g i n m ne a]
    refine work_spec g i rfl rfl rfl ?_
    intro j
    obtain ⟨p,h,u,t⟩ := s j
    exact ⟨p,by simp only [represents,Args.put,encode,dif_pos j.isLt]; exact ⟨h,u⟩,t⟩
  obtain ⟨n,m,s⟩ := exists_code (B:=B) x
  exact ⟨fun ⟨_,_,z,k⟩ => (eq _ _ z).mp k,fun k => ⟨n,m,s,(eq n m s).mpr k⟩⟩

theorem hit_mask (h : StepModel B S) (i j : Fin (r+1)) (d e a : O)
    (x : Vec (Obj A)) :
    hit (B.mask i (fun _ => a)) j d e x ↔
      ∃ b, (j = i → b < a) ∧ dataAt B j d e b x := by
  apply exists_congr; intro b
  by_cases eq : j = i
  · subst j; rw [prior h]; simp
  simp [dataAt,Frame.mask,eq]
  rfl

#print axioms rule
end Packed
end OmegaY.PTO.Gap.Aux.Joint
